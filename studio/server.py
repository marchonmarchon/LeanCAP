"""Loopback-only local service. Bound work, validate origin and isolate compute jobs."""

import argparse
import base64
import os
import secrets
import signal
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from studio.research import (
    compute,
    encode,
    parse,
    field,
    explore,
    extract,
    load_example,
    reconcile_case,
    package,
    review,
    sweep,
    ROOT,
)
from audit170 import require

HERE = Path(__file__).parent
slots = threading.BoundedSemaphore(2)


def worker(a):
    op = a["action"]
    d = a.get("data")
    if op == "import":
        from studio.exchange import extract as read_source

        return read_source(d)
    if op == "plan":
        from studio.assist import select

        return select(d["model"], d["goal"], d["width"])
    if op == "parse":
        return parse(d)
    if op == "example":
        return load_example(d)
    if op == "explore":
        return explore(d)
    if op == "sweep":
        return sweep(d)
    if op == "field":
        return field(d)
    if op == "pair":
        if d["schema"] == "leancap.sources/2":
            d, _ = extract(d)
        return reconcile_case(d, a.get("bounds"), a.get("tolerance", "0"))
    if op == "review":
        return review(base64.b64decode(d, validate=True))
    if op == "export":
        b, r = package(d, a.get("check") is True)
        return dict(zip=base64.b64encode(b).decode(), report=r)
    require(op in ("preview", "check"), "unknown action")
    r, s, l = compute(d, op == "check")
    return dict(report=r, proofs=s, logs={k: v[-1200:] for k, v in l.items()})


def isolated(a):
    with slots:
        proc = subprocess.Popen(
            [sys.executable, "-m", "studio.server", "--worker"],
            cwd=ROOT,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
        try:
            out, err = proc.communicate(encode(a), timeout=300)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            raise ValueError("Computation exceeded five minutes")
    require(
        proc.returncode == 0,
        err.decode(errors="replace")[-1000:] or "computation failed",
    )
    result = parse(out)
    if "error" in result:
        raise ValueError(result["error"])
    return result["value"]


def batch(items, check=False):
    require(type(items) is list and 1 <= len(items) <= 500, "1 to 500 input cases")

    def run(d):
        try:
            r = isolated(dict(action="check" if check else "preview", data=d))["report"]
            return dict(status=r["status"], report=r)
        except Exception as exc:
            from studio.assist import guidance

            return dict(status="unresolved", reason=str(exc)[:500], next=guidance(exc))

    with ThreadPoolExecutor(max_workers=2) as pool:
        keys = [encode(x) for x in items]
        unique = dict(zip(keys, items))
        results = dict(zip(unique, pool.map(run, unique.values())))
        return [results[key] for key in keys]


class Handler(BaseHTTPRequestHandler):
    def setup(self):
        super().setup()
        self.connection.settimeout(15)

    def send(self, b, mime="application/json", code=200):
        self.send_response(code)
        self.send_header("Content-Type", mime + "; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'",
        )
        self.end_headers()
        self.wfile.write(b)

    def do_GET(self):
        names = {
            "/": ("index.html", "text/html"),
            "/app.js": ("app.js", "text/javascript"),
            "/style.css": ("style.css", "text/css"),
        }
        if self.path not in names or self.headers.get("Host") != self.server.address:
            return self.send_error(404)
        name, mime = names[self.path]
        self.send(
            (HERE / name)
            .read_bytes()
            .replace(b"__SESSION__", self.server.token.encode()),
            mime,
        )

    def do_POST(self):
        if (
            self.path != "/api"
            or self.headers.get("Host") != self.server.address
            or self.headers.get("Origin") != "http://" + self.server.address
            or self.headers.get("X-Session") != self.server.token
            or self.headers.get_content_type() != "application/json"
        ):
            return self.send_error(403)
        try:
            n = int(self.headers["Content-Length"])
            require(0 < n <= 6_000_000, "request too large")
            a = parse(self.rfile.read(n))
            if a["action"] == "batch":
                result = batch(a["data"], a.get("check") is True)
            else:
                result = isolated(a)
            self.send(encode(result))
        except Exception as exc:
            from studio.assist import guidance

            self.send(
                encode(dict(error=str(exc)[:1800] + " " + guidance(exc))), code=400
            )


def serve(port):
    with ThreadingHTTPServer(("127.0.0.1", port), Handler) as http:
        http.address = "127.0.0.1:" + str(http.server_port)
        http.token = secrets.token_urlsafe()
        print("Open http://" + http.address + "  •  Ctrl+C to stop", flush=True)
        http.serve_forever()


def main(cmd):
    ap = argparse.ArgumentParser(
        prog="leancap " + cmd,
        description="Local workbench for model input and evidence",
    )
    if cmd == "studio":
        ap.add_argument("--port", type=int, default=8765)
        return serve(ap.parse_args().port)
    ap.add_argument("input", type=Path)
    if cmd != "review":
        ap.add_argument("output", type=Path)
    if cmd in ("survey", "auto", "bundle"):
        ap.add_argument("--lean", action="store_true")
    if cmd == "auto":
        ap.add_argument(
            "--goal",
            default="auto",
            choices=["auto", "interval", "segment", "decay", "cycle", "stability"],
        )
        ap.add_argument("--width", default="0.000001")
    a = ap.parse_args()
    try:
        raw = a.input.read_bytes()
        if cmd == "review":
            print(
                encode(
                    isolated(dict(action="review", data=base64.b64encode(raw).decode()))
                ).decode()
            )
            return
        d = parse(raw)
        if cmd == "bundle":
            payload = isolated(dict(action="export", data=d, check=a.lean))
            with a.output.open("xb") as f:
                f.write(base64.b64decode(payload["zip"]))
            print(payload["report"]["status"])
            return
        if cmd == "convert":
            result = isolated(dict(action="import", data=d))
        elif cmd == "auto":
            case = dict(schema="leandog.auto/2", model=d, goal=a.goal, width=a.width)
            result = isolated(dict(action="check" if a.lean else "preview", data=case))
            result["input"] = case
        elif cmd == "survey":
            result = batch(d, a.lean)
        else:
            require(
                d["schema"]
                in (
                    "leancap.flow/2",
                    "leancap.section/2",
                    "leandog.variational/2",
                    "leandog.refine/2",
                    "leandog.locate/2",
                    "leandog.hopf/2",
                    "leandog.lift/2",
                    "leandog.timed/2",
                ),
                "flow or section required",
            )
            result = compute(d)[0]
        with a.output.open("xb") as f:
            f.write(encode(result))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        ap.error(str(exc))


if __name__ == "__main__":
    if sys.argv[1:] == ["--worker"]:
        import resource

        resource.setrlimit(resource.RLIMIT_CPU, (280, 285))
        try:
            sys.stdout.buffer.write(
                encode(dict(value=worker(parse(sys.stdin.buffer.read()))))
            )
        except Exception as e:
            sys.stdout.buffer.write(
                encode(dict(error=str(e)[:1800] or type(e).__name__))
            )
