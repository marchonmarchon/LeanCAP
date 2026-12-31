"""Browser regression suite on a live loopback server. No mocked API calls."""

import os
import secrets
import shutil
import sys
import tempfile
import threading
from pathlib import Path
from playwright.sync_api import sync_playwright
from studio.server import Handler, ThreadingHTTPServer


def run():
    with (
        ThreadingHTTPServer(("127.0.0.1", 0), Handler) as http,
        tempfile.TemporaryDirectory() as tmp,
    ):
        http.address = "127.0.0.1:" + str(http.server_port)
        http.token = secrets.token_urlsafe()
        threading.Thread(target=http.serve_forever, daemon=True).start()
        with sync_playwright() as pw:
            browser = pw.chromium.launch(
                executable_path=os.environ.get("CHROME")
                or shutil.which("google-chrome"),
                args=["--disable-dev-shm-usage"],
            )
            page = browser.new_page(viewport={"width": 1380, "height": 920})
            page.set_default_timeout(340000)
            errors = []
            page.on("pageerror", lambda e: errors.append(str(e)))
            page.goto("http://" + http.address)

            def ready():
                page.wait_for_selector("body:not(.busy)")
                assert not errors, errors
                assert page.is_hidden("#message"), page.inner_text("#message")

            def click(id):
                page.click("#" + id)
                ready()

            ready()
            assert page.locator("svg.chart polyline").count() == 1
            if os.getenv("SCREEN"):
                page.screenshot(path=os.environ["SCREEN"])
            assert (
                page.request.post("http://" + http.address + "/api", data={}).status
                == 403
            )
            click("importModel")
            click("exampleSource")
            click("parseModel")
            assert "B = 2" in page.input_value("#parameters")
            assert "sha256" in page.inner_text("#page")
            click("run")
            page.select_option("#component", "1")
            assert "y" in page.inner_text("#graph")
            page.select_option("#par", "B")
            page.fill("#min", "1")
            page.fill("#max", "3")
            click("locate")
            assert "supercritical" in page.inner_text("#evidence")
            click("tab1")
            with page.expect_download() as native:
                click("exchange")
            assert native.value.suggested_filename == "LeanDog-model.zip"
            click("proof")
            click("suggest")
            assert "Local solution" in page.inner_text("#plan")
            page.select_option("#goal", "stability")
            click("suggest")
            assert "Unresolved" in page.inner_text("#plan")
            if "--lean" in sys.argv:
                page.select_option("#goal", "segment")
                click("automatic")
                assert "Lean replay" in page.inner_text("#evidence")
            click("tab0")
            click("restore")
            click("tab0")
            page.fill("#initial", "0.06, 0")
            click("run")
            click("time")
            click("scan")
            assert page.locator("circle[data-i]").count() >= 41
            with page.expect_download() as scan:
                click("csv")
            assert "trace,determinant" in scan.value.path().read_text().splitlines()[0]
            click("proof")
            click("prepare")
            click("preview")
            assert "Stuart" in page.inner_text("#evidence")
            if "--lean" in sys.argv:
                click("check")
                assert "Lean replay" in page.inner_text("#evidence")
                click("publish")
                proof = Path(tmp, "verified.zip")
                with page.expect_download() as proof_info:
                    click("zip")
                proof_info.value.save_as(proof)
                click("inspect")
                page.set_input_files("#upload", proof)
                ready()
                assert "Lean replay" in page.inner_text("#page")
                click("loadReviewed")
                click("preview")
            page.fill("#case", "{}")
            assert "refresh" in page.inner_text("#evidence")
            click("tab1")
            click("apply")
            click("tab5")
            bundle = Path(tmp, "test.zip")
            with page.expect_download() as info:
                click("zip")
            info.value.save_as(bundle)
            click("inspect")
            page.set_input_files("#upload", bundle)
            ready()
            assert "Recomputed result" in page.inner_text("#page")
            click("loadReviewed")
            click("tab3")
            click("preview")
            assert "0.06268" in page.inner_text("#evidence")
            click("fit")
            click("preview")
            assert "3129/50000" in page.inner_text("#evidence")
            click("tab3")
            click("paste")
            page.fill("#doi", "10.0000/test")
            click("extract")
            assert "Growing" in page.inner_text("#evidence")
            click("tab7")
            click("batch")
            assert "0 unresolved of 2" in page.inner_text("#page")
            click("case0")
            assert "Gray" in page.inner_text("#page")
            page.set_viewport_size({"width": 390, "height": 844})
            for i in range(8):
                click("tab" + str(i))
                assert page.evaluate(
                    "document.documentElement.scrollWidth <= innerWidth+1"
                ), i
            page.set_viewport_size({"width": 1380, "height": 920})
            for key in (
                "brusselator",
                "coupledHopf",
                "rational",
                "lift",
                "floquet",
                "bautin",
                "cusp",
                "ricker",
            ):
                page.select_option("#example", key)
                ready()
                symbolic = key in ("floquet", "bautin", "cusp", "ricker")
                click("preview" if symbolic else "check")
                expected = (
                    "unverified proposal"
                    if symbolic
                    else (
                        "Python algebra"
                        if key in ("brusselator", "coupledHopf")
                        else "Python arithmetic"
                    )
                )
                assert expected in page.inner_text("#evidence"), key
                click("publish")
                with page.expect_download() as artefact:
                    click("zip")
                assert artefact.value.failure() is None
            print("PASS all eight Alpha 3 examples and evidence exports")
            browser.close()
        http.shutdown()
    print(
        "PASS live browser workflows, edit invalidation, mobile width and origin guard"
    )


if __name__ == "__main__":
    run()
