"use strict";
const $ = (id) => document.getElementById(id),
  fmt = (x) => JSON.stringify(x, null, 2);
const esc = (x) =>
  String(x).replace(
    /[&<>"']/g,
    (c) =>
      ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[
        c
      ],
  );
const demo = {
  schema: "leancap.model/2",
  states: ["x", "y"],
  parameters: { mu: "1", omega: "2", shear: "-1" },
  rhs: [
    "mu*x - (x^2+y^2)*x - (omega+shear*(x^2+y^2))*y",
    "(omega+shear*(x^2+y^2))*x + mu*y - (x^2+y^2)*y",
  ],
  initial: ["0.06", "0"],
  time: "14",
  steps: 700,
};
const predator = {
  schema: "leancap.model/2",
  states: ["prey", "predator"],
  parameters: { r: "1", a: "1", m: "1" },
  rhs: ["r*prey-a*prey*predator", "a*prey*predator-m*predator"],
  initial: ["1.5", "0.6"],
  time: "20",
  steps: 800,
};
const tabs = [
  "Model",
  "Explore",
  "Certify",
  "Compare",
  "Reconcile",
  "Publish",
  "Review",
  "Survey",
];
const icons = [
  "M3 5h14M3 11h14M3 17h14M7 3v4m6 2v4m-5 2v4",
  "M2 2v16h16M4 14l4-8 4 5 6-8",
  "M10 2l7 3v6q0 5-7 8-7-3-7-8V5zM6 10l3 3 5-6",
  "M2 4h7v13H2zM12 4h6v13h-6z",
  "M2 6h15l-4-4m5 12H3l4 4",
  "M10 14V2M5 7l5-5 5 5M3 12v6h14v-6",
  "M14 14l5 5M15 9a6 6 0 1 1-12 0 6 6 0 1 1 12 0",
  "M2 3h16v14H2zM2 8h16M2 13h16M7 3v14",
];
let model = structuredClone(demo),
  data = model,
  tab = 1,
  results = null,
  plot = null,
  scan = null,
  batch = [],
  rows = [],
  review = null,
  paired = null,
  busy = false,
  mode = "phase";
const card = (title, body) =>
  '<article class="card"><h2>' + esc(title) + "</h2>" + body + "</article>";
const btn = (id, title, primary = false) =>
  '<button id="' +
  id +
  '" class="' +
  (primary ? "primary" : "") +
  '">' +
  esc(title) +
  "</button>";
const actions = (...buttons) =>
  '<div class="row actions">' + buttons.join("") + "</div>";
const pre = (o) => "<pre>" + esc(typeof o === "string" ? o : fmt(o)) + "</pre>";
const editor = (id, o, n = 14) =>
  '<textarea spellcheck="false" aria-label="' +
  id +
  '" id="' +
  id +
  '" rows="' +
  n +
  '">' +
  esc(fmt(o)) +
  "</textarea>";
const input = (id, t, v) =>
  '<div><label for="' +
  id +
  '">' +
  esc(t) +
  '</label><input id="' +
  id +
  '" value="' +
  esc(v) +
  '"></div>';
const table = (headers, body) =>
  '<div class="scroll"><table><thead><tr>' +
  headers.map((h) => "<th>" + esc(h) + "</th>").join("") +
  "</tr></thead><tbody>" +
  body
    .map(
      (row) =>
        "<tr>" + row.map((v) => "<td>" + esc(v) + "</td>").join("") + "</tr>",
    )
    .join("") +
  "</tbody></table></div>";
function tag(t) {
  return (
    '<span class="tag ' +
    (t === "Lean replay" ? "good" : "") +
    '">' +
    esc(t) +
    "</span>"
  );
}
function download(file, b, type = "application/json") {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([b], { type }));
  a.download = file;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 3000);
}
async function api(action, data, extra = {}) {
  const r = await fetch("/api", {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      "X-Session": document.querySelector("[name=session]").content,
    },
    body: JSON.stringify({ action, data, ...extra }),
  });
  const v = await r.json();
  if (!r.ok) throw Error(v.error);
  return v;
}
async function task(f) {
  if (busy) return;
  busy = true;
  $("message").hidden = true;
  document.body.classList.add("busy");
  $("status").textContent = "Computing…";
  const lock = (b) =>
    document
      .querySelectorAll("button,select,input:not([type=file]),textarea")
      .forEach((e) => (e.disabled = b));
  lock(true);
  try {
    await f();
  } catch (e) {
    $("message").hidden = false;
    $("message").textContent = e.message;
    window.scrollTo(0, 0);
  } finally {
    busy = false;
    lock(false);
    document.body.classList.remove("busy");
    $("status").textContent = "Local session";
  }
}
function bind(id, f) {
  if ($(id)) $(id).onclick = () => task(f);
}
function setData(d) {
  data = d;
  results = null;
  if (d.schema === "leancap.model/2") {
    model = d;
    plot = null;
    scan = null;
  }
  if (["leancap.audit/1", "leancap.sources/2"].includes(d.schema)) paired = d;
}
function active() {
  return data.schema || "No input";
}
function setDataForPlot() {
  data = model;
  results = null;
}
function go(t) {
  tab = t;
  $("workflow").selectedIndex =
    t === 6 ? 2 : t === 7 ? 3 : t === 3 || t === 4 ? 1 : 0;
  $("tabs").innerHTML = tabs
    .map(
      (name, i) =>
        '<button id="tab' +
        i +
        '" class="' +
        (i === t ? "active" : "") +
        '"><svg viewBox="0 0 21 21" stroke="currentColor" stroke-width="1.65" fill="none" stroke-linecap="round" stroke-linejoin="round"><path d="' +
        icons[i] +
        '"/></svg>' +
        name +
        "</button>",
    )
    .join("");
  tabs.forEach((_, i) => bind("tab" + i, () => navigate(i)));
  $("kicker").textContent =
    $("workflow").selectedOptions[0].text + "   /   " + tabs[t];
  $("title").textContent = [
    "Model definition",
    "Dynamics explorer",
    "Certificate checker",
    "Source comparison",
    "Parameter reconciliation",
    "Reproducibility package",
    "Independent review",
    "Systematic review",
  ][t];
  $("page").innerHTML = "";
  [
    modelPage,
    explorePage,
    certPage,
    comparePage,
    fitPage,
    publishPage,
    reviewPage,
    batchPage,
  ][t]();
}
async function navigate(i) {
  if (i === 1) {
    if (!plot) await runModel(model);
    else if (data !== model) setDataForPlot();
  }
  if (
    i === 3 &&
    (!paired || !["leancap.audit/1", "leancap.sources/2"].includes(data.schema))
  ) {
    setData(paired || (await api("example", "gray")));
  }
  if (i === 7 && !batch.length)
    batch = await Promise.all(["gray", "chem"].map((v) => api("example", v)));
  go(i);
}
async function runModel(d) {
  const p = await api("explore", d);
  setData(d);
  plot = p;
  mode = "phase";
  go(1);
}
async function load(d) {
  if (Array.isArray(d)) {
    batch = d;
    rows = [];
    go(7);
    return;
  }
  if (!d || typeof d.schema !== "string")
    throw Error("Expected a LeanDog case or array of cases");
  if (d.schema === "leandog.source/2") {
    const imported = await api("import", d);
    setData(imported);
    go(0);
    return;
  }
  if (d.schema === "leancap.model/2") return runModel(d);
  setData(d);
  go(
    ["leancap.audit/1", "leancap.sources/2"].includes(d.schema)
      ? 3
      : ["leancap.reconcile/1", "leancap.search/2"].includes(d.schema)
        ? 4
        : 2,
  );
}
function formula() {
  return (
    '<div class="formula">' +
    model.rhs.map((r, i) => esc(model.states[i] + "′ = " + r)).join("<br>") +
    "</div>"
  );
}
function sourcePanel() {
  return card(
    "Import equations",
    "<p>Paste one assignment per line. Use dx for the derivative of x. Declare every parameter with a decimal or fraction.</p>" +
      '<label for="lang">Source notation</label><select id="lang"><option value="python">Python</option><option value="latex">LaTeX</option><option value="julia">Julia</option><option value="matlab">MATLAB</option><option value="r">R</option></select>' +
      input("locator", "Source and location", "Model notes") +
      '<div class="inputs">' +
      input("importNames", "States in order", "x, y") +
      input("importInitial", "Initial state", "0.5, 2") +
      "</div>" +
      '<label for="snippet">Equation excerpt</label><textarea id="snippet" rows="6" spellcheck="false">A = 1\nB = 2\ndx = A - (B+1)*x + x**2*y\ndy = B*x - x**2*y</textarea>' +
      actions(
        btn("parseModel", "Read equations", true),
        btn("exampleSource", "LaTeX example"),
      ) +
      "<p>Review the imported equations before running. Uses the end time and step count on the left. No source code runs.</p>",
  );
}
function modelPage() {
  if (data !== model) setDataForPlot();
  const content =
    input("stateNames", "State names, in order", model.states.join(", ")) +
    '<label for="equations">Derivatives, one per state</label><textarea id="equations" rows="4" spellcheck="false">' +
    esc(model.rhs.join("\n")) +
    "</textarea>" +
    '<label for="parameters">Parameters, one name = value per line</label><textarea id="parameters" rows="4" spellcheck="false">' +
    esc(
      Object.entries(model.parameters)
        .map(([k, v]) => k + " = " + v)
        .join("\n"),
    ) +
    "</textarea>" +
    input(
      "initial",
      "Initial values, in state order",
      model.initial.join(", "),
    ) +
    '<div class="inputs">' +
    input("duration", "End time", model.time) +
    input("steps", "Integration steps", model.steps) +
    "</div>";
  $("page").innerHTML =
    '<div class="grid">' +
    card(
      "Equations and initial conditions",
      "<p>Use explicit multiplication and powers up to four. Enter constants as fractions or decimals.</p>" +
        content +
        actions(
          btn("run", "Apply and explore", true),
          btn("restore", "Reset example"),
        ),
    ) +
    "<div>" +
    sourcePanel() +
    card(
      "Applied system",
      formula() +
        table(["Parameter", "Value"], Object.entries(model.parameters)) +
        "<p>Only applied values feed the other workspaces. Use Compare for manuscript and code assignments.</p>" +
        btn("source", "Import source pair") +
        (model.source
          ? "<h3>Original excerpt</h3><p>Check for edits since import.</p>" +
            pre(model.source)
          : "") +
        "<details><summary>Applied JSON</summary>" +
        pre(model) +
        "</details>",
    ) +
    "</div></div>";
  bind("parseModel", async () => {
    const list = (id) =>
      $(id)
        .value.split(",")
        .map((v) => v.trim());
    await load({
      schema: "leandog.source/2",
      text: $("snippet").value,
      language: $("lang").value,
      locator: $("locator").value,
      states: list("importNames"),
      initial: list("importInitial"),
      time: $("duration").value,
      steps: Number($("steps").value),
    });
    $("equations").focus();
  });
  bind("exampleSource", async () => {
    const spec = await api("example", "source");
    $("lang").value = spec.language;
    $("snippet").value = spec.text;
    $("locator").value = spec.locator;
    $("importNames").value = spec.states.join(", ");
    $("importInitial").value = spec.initial.join(", ");
  });
  bind("run", () => runModel(readModel()));
  bind("restore", () => runModel(structuredClone(demo)));
  bind("source", () => navigate(3));
}
function readModel() {
  const list = (id, sep) =>
    $(id)
      .value.split(sep)
      .map((x) => x.trim())
      .filter(Boolean);
  const pairs = list("parameters", "\n").map((s) =>
    s.split("=").map((x) => x.trim()),
  );
  if (
    !pairs.every((a) => a.length === 2) ||
    new Set(pairs.map((a) => a[0])).size !== pairs.length
  )
    throw Error("Expected one unique parameter assignment per line");
  return {
    schema: "leancap.model/2",
    ...(model.source ? { source: model.source } : {}),
    states: list("stateNames", ","),
    parameters: Object.fromEntries(pairs),
    rhs: list("equations", "\n"),
    initial: list("initial", ","),
    time: $("duration").value,
    steps: Number($("steps").value),
  };
}
const num = (v) =>
  String(v)
    .split("/")
    .map(Number)
    .reduce((a, b) => a / b);
const nice = (v) => Number(v.toPrecision(5)).toString();
function tick(v, span) {
  if (Math.abs(v) < span * 1e-12) return "0";
  const t = Number(v.toPrecision(4)).toString();
  return t.length > 7 ? v.toExponential(2) : t;
}
function draw() {
  const sweeping = mode === "scan",
    phase = mode === "phase" && model.states.length > 1;
  const points = sweeping ? scan.points : plot.path;
  if (!points.length) {
    $("graph").textContent = "No roots located.";
    return;
  }
  const index = Number($("component").value);
  const coords = points.map((p) =>
    phase ? [p[1], p[2]] : [p[0], p[index + 1]],
  );
  let [a, b, c, d] = [
    Math.min(...coords.map((p) => p[0])),
    Math.max(...coords.map((p) => p[0])),
    Math.min(...coords.map((p) => p[1])),
    Math.max(...coords.map((p) => p[1])),
  ];
  if (phase) {
    let r = Math.max(b - a, (d - c) * 1.5, 1e-8) / 2;
    let u = (a + b) / 2,
      v = (c + d) / 2;
    if (Math.abs(u) < r * 0.0001) u = 0;
    if (Math.abs(v) < r * 0.0001) v = 0;
    a = u - r;
    b = u + r;
    c = v - r / 1.5;
    d = v + r / 1.5;
  }
  const dx = (b - a || 1) * 0.08,
    dy = (d - c || 1) * 0.08;
  a -= dx;
  b += dx;
  c -= dy;
  d += dy;
  const X = (x) => 65 + ((x - a) / (b - a)) * 540,
    Y = (y) => 385 - ((y - c) / (d - c)) * 360;
  let s =
    '<svg font-family="sans-serif" font-size="13" fill="#516674" class="chart" viewBox="0 0 640 445" role="img" aria-label="Computed dynamics plot" xmlns="http://www.w3.org/2000/svg">';
  for (let i = 0; i <= 6; i++) {
    let x = 65 + i * 90,
      y = 385 - i * 60;
    s +=
      '<path d="M' +
      x +
      " 25V385 M65 " +
      y +
      'H605" stroke="#e1e8eb"/><text x="' +
      x +
      '" y="405" text-anchor="middle">' +
      tick(a + ((b - a) * i) / 6, b - a) +
      '</text><text x="56" y="' +
      (y + 4) +
      '" text-anchor="end">' +
      tick(c + ((d - c) * i) / 6, d - c) +
      "</text>";
  }
  if (a < 0 && b > 0) s += '<path stroke="#9baeb6" d="M' + X(0) + ' 25V385"/>';
  if (c < 0 && d > 0) s += '<path stroke="#9baeb6" d="M65 ' + Y(0) + 'H605"/>';
  s +=
    '<text x="335" y="435" text-anchor="middle">' +
    esc(phase ? model.states[0] : sweeping ? scan.key : "Time") +
    '</text><text x="66" y="16">' +
    esc(model.states[phase ? 1 : index]) +
    "</text>";
  if (!sweeping)
    s +=
      '<polyline points="' +
      coords
        .map(([x, y]) => X(x).toFixed(3) + "," + Y(y).toFixed(3))
        .join(" ") +
      '" fill="none" stroke="#007e72" stroke-width="2.6" stroke-linejoin="round"/>';
  coords.forEach(([x, y], i) => {
    const color = sweeping
      ? { stable: "#007e72", unstable: "#c86326", critical: "#7151be" }[
          points[i][3]
        ]
      : i === 0
        ? "#ed8a3b"
        : "#1e425b";
    if (sweeping || !i || i === points.length - 1)
      s +=
        '<circle data-i="' +
        i +
        '" cx="' +
        X(x) +
        '" cy="' +
        Y(y) +
        '" r="' +
        (sweeping ? 4 : 5) +
        '" fill="' +
        color +
        '" stroke="white"/>';
  });
  $("graph").innerHTML = s + "</svg>";
  const svg = $("graph").firstChild;
  svg.onpointermove = (e) => {
    let p = new DOMPoint(e.clientX, e.clientY).matrixTransform(
        svg.getScreenCTM().inverse(),
      ),
      best = Infinity,
      k = 0;
    coords.forEach(([x, y], i) => {
      let dist = (X(x) - p.x) ** 2 + (Y(y) - p.y) ** 2;
      if (dist < best) {
        best = dist;
        k = i;
      }
    });
    $("readout").textContent = (
      sweeping
        ? [scan.key, ...model.states, "type", "trace", "det"]
        : ["t", ...model.states]
    )
      .map(
        (v, j) =>
          v +
          " " +
          (typeof points[k][j] === "number"
            ? nice(points[k][j])
            : points[k][j]),
      )
      .join("   ·   ");
  };
  svg.onclick = (e) => {
    if (sweeping && e.target.dataset.i !== undefined) {
      $("p" + Object.keys(model.parameters).indexOf(scan.key)).value =
        scan.points[e.target.dataset.i][0].toFixed(8);
      $("readout").textContent = "Parameter selected. Apply to recompute.";
    }
  };
}
function explorePage() {
  const pars = Object.entries(model.parameters);
  $("page").innerHTML =
    '<div class="grid"><div>' +
    card(
      "Trajectory and equilibria",
      actions(
        btn("phase", "Phase plane"),
        btn("time", "Time series"),
        '<select id="component" aria-label="Vertical coordinate for time series or scan">' +
          model.states
            .map((v, i) => '<option value="' + i + '">' + esc(v) + "</option>")
            .join("") +
          "</select>",
        ...(scan ? [btn("branch", "Parameter scan")] : []),
        '<div class="space"></div>',
        tag("Numerical"),
      ) +
        '<div id="graph"></div><div id="readout">Move over the curve to inspect a point.</div><div class="metrics">' +
        ["Time span", "Integration steps", "States"]
          .map(
            (v, i) =>
              "<div><small>" +
              v +
              '</small><div class="metric">' +
              esc(["0–" + model.time, model.steps, model.states.length][i]) +
              "</div></div>",
          )
          .join("") +
        "</div>" +
        actions(
          btn("svg", "Export SVG"),
          btn("csv", mode === "scan" ? "Equilibria CSV" : "Trajectory CSV"),
          btn("importModel", "Import equations"),
          btn("exchange", "Export solver files"),
          btn("proof", "Choose certificate", true),
        ),
    ) +
    card("Applied equations", formula() + btn("edit", "Edit model")) +
    "</div><div>" +
    card(
      "Parameters",
      '<div class="inputs">' +
        pars.map(([k, v], i) => input("p" + i, k, v)).join("") +
        "</div>" +
        input("span", "End time", model.time) +
        input("steps", "RK4 steps", model.steps) +
        actions(btn("apply", "Apply and recompute", true)),
    ) +
    card(
      "Parameter scan",
      '<p>Search for equilibria in a planar model. Roots can be missed.</p><select id="par" aria-label="Parameter">' +
        pars.map(([k]) => "<option>" + esc(k) + "</option>").join("") +
        '</select><div class="inputs">' +
        input("min", "From", "-1") +
        input("max", "To", "1") +
        "</div>" +
        actions(
          btn("scan", "Scan 41 values"),
          btn("locate", "Find Hopf points"),
        ) +
        "<p>Green indicates stable, orange unstable and purple critical. Click a point to select its parameter.</p>",
    ) +
    "</div></div>";
  draw();
  $("component").onchange = () => {
    if (mode === "phase") {
      mode = "time";
    }
    draw();
  };
  bind("apply", () =>
    runModel({
      ...model,
      time: $("span").value,
      steps: Number($("steps").value),
      parameters: Object.fromEntries(
        pars.map(([k], i) => [k, $("p" + i).value]),
      ),
    }),
  );
  for (const [id, m] of [
    ["phase", "phase"],
    ["time", "time"],
    ["branch", "scan"],
  ])
    bind(id, () => {
      mode = m;
      $("csv").textContent =
        mode === "scan" ? "Equilibria CSV" : "Trajectory CSV";
      draw();
    });
  bind("locate", async () => {
    const d = {
      schema: "leandog.locate/2",
      model,
      parameter: $("par").value,
      interval: [$("min").value, $("max").value],
    };
    const result = await api("check", d);
    setData(d);
    results = result;
    go(2);
  });
  bind("scan", async () => {
    let key = $("par").value;
    scan = {
      ...(await api("sweep", {
        parameter: key,
        model,
        interval: [$("min").value, $("max").value],
      })),
      key,
    };
    mode = "scan";
    explorePage();
  });
  bind("svg", () =>
    download("LeanDog.svg", $("graph").innerHTML, "image/svg+xml"),
  );
  bind("csv", () =>
    download(
      mode === "scan" ? "equilibria.csv" : "trajectory.csv",
      (mode === "scan" && scan
        ? [
            [
              scan.key,
              ...model.states,
              "classification",
              "trace",
              "determinant",
            ],
            ...scan.points,
          ]
        : [["time", ...model.states], ...plot.path]
      )
        .map((p) => p.join(","))
        .join("\n"),
      "text/csv",
    ),
  );
  bind("importModel", () => {
    go(0);
    $("snippet").focus();
  });
  bind("exchange", async () => {
    const v = await api("export", model);
    download(
      "LeanDog-model.zip",
      Uint8Array.from(atob(v.zip), (c) => c.charCodeAt(0)),
      "application/zip",
    );
  });
  bind("edit", () => go(0));
  bind("proof", () => {
    setData(model);
    go(2);
  });
}
function resultPanel() {
  if (!results)
    return card(
      "Evidence",
      "<p>No result for the current input. Preview generates a proposal. Check runs the applicable verifier.</p>",
    );
  const r = results.report,
    summary = { ...r };
  if (summary.path) {
    summary.final = summary.path.at(-1);
    delete summary.path;
  }
  if (summary.cover) {
    summary.pieces = summary.cover.length;
    delete summary.cover;
  }
  const extra = r.parameter_changes
    ? table(
        ["Parameter", "Paper", "Code"],
        Object.entries(r.parameter_changes).map(([k, v]) => [k, ...v]),
      ) +
      table(
        ["Spectrum", "Paper", "Code"],
        [["At point", r.left.claim, r.right.claim]],
      ) +
      "<p>" +
      esc(
        r.equivalent_at_parameters
          ? "Fields agree at entered parameters."
          : "Different nominal fields.",
      ) +
      "</p>"
    : "";
  const fields = [
    "speed",
    "lipschitz",
    "radius",
    "scope",
    "stability",
    "period",
    "multiplier_bound",
    "criticality",
    "crossingRate",
    "firstLyapunov",
    "cycleSide",
    "quarticFocus",
    "exponents",
    "periodBounds",
    "multiplierLower",
    "multiplierUpper",
    "uniqueness",
    "squared_contraction",
    "period_pi",
    "exponent",
    "squared_radius",
    "radial_multiplier",
    "multiplier",
    "claim",
    "minimum",
    "nearest",
    "discovered",
    "cost",
    "outcome",
    "pieces",
  ];
  return card(
    "Evidence",
    "<p>" +
      tag(r.status) +
      "</p>" +
      extra +
      (r.candidates && r.coordinates
        ? table(
            [...r.coordinates, "Crossing rate", "Criticality", "Cycle side"],
            r.candidates.map((a) => [
              ...a.point,
              a.crossingRate,
              a.criticality,
              a.cycleSide,
            ]),
          )
        : "") +
      (r.selection
        ? "<h3>" +
          esc(r.selection.method) +
          "</h3>" +
          (r.selection.attempts.length
            ? table(
                ["Attempt", "Reason", "Next step"],
                r.selection.attempts.map((a) => [a.method, a.reason, a.next]),
              )
            : "")
        : "") +
      (r.modes
        ? table(
            ["Mode", "Determinant", "Spectrum"],
            r.modes.map((m) => [m.mode, m.determinant, m.claim]),
          )
        : "") +
      table(
        ["Property", "Result"],
        fields
          .filter((k) => k in summary)
          .map((k) => [k.replaceAll("_", " "), String(summary[k])]),
      ) +
      "<details open><summary>Report</summary>" +
      pre(summary) +
      "</details>" +
      (r.cover
        ? "<details><summary>Section cover</summary>" +
          pre(r.cover) +
          "</details>"
        : "") +
      Object.entries(results.proofs || {})
        .map(
          ([k, v]) =>
            "<details><summary>" +
            esc(k) +
            ".lean</summary>" +
            pre(v) +
            "</details>",
        )
        .join("") +
      (Object.keys(results.logs || {}).length
        ? "<details><summary>Kernel replay</summary>" +
          pre(results.logs) +
          "</details>"
        : "") +
      actions(btn("publish", "Prepare package", true)),
  );
}
function editCase(title, note, more = "", buttons = "") {
  const interval = [
    "leancap.flow/2",
    "leancap.section/2",
    "leandog.refine/2",
    "leandog.lift/2",
    "leandog.hopf/2",
    "leandog.locate/2",
    "leandog.timed/2",
    "leandog.variational/2",
  ].includes(active());
  $("page").innerHTML =
    '<div class="grid"><div>' +
    more +
    card(
      title,
      "<p>" +
        esc(note) +
        "</p>" +
        editor("case", data, 17) +
        actions(
          ...(interval ? [] : [btn("preview", "Preview")]),
          btn(
            "check",
            ["leandog.locate/2", "leandog.hopf/2"].includes(active())
              ? "Check local conditions"
              : active() === "leandog.auto/2"
                ? "Run selected check"
                : interval
                  ? "Compute enclosure"
                  : "Check with Lean",
            true,
          ),
          buttons,
        ),
    ) +
    '</div><div id="evidence">' +
    resultPanel() +
    "</div></div>";
  $("case").oninput = () => {
    results = null;
    $("evidence").innerHTML =
      "<p>Edited input. Apply a check to refresh evidence.</p>";
  };
  for (const op of ["preview", "check"])
    bind(op, async () => {
      const d = await api("parse", $("case").value);
      setData(d);
      $("evidence").innerHTML = "Computing…";
      try {
        results = await api(op, d);
      } finally {
        go(tab);
      }
    });
  bind("publish", () => go(5));
}
function certPage() {
  const from = card(
    "Choose a check manually",
    formula() +
      '<label for="method">Claim or computation</label><select id="method"><option value="stuart">Stuart–Landau cycle</option><option value="track">Linked Taylor certificate</option><option value="energy">Lyapunov search</option><option value="variational">Variational flow</option><option value="picard">Lean solution box</option><option value="flow">Validated trajectory</option><option value="section">Planar return and stability</option><option value="spectrum">Equilibrium spectrum</option><option value="system">Equilibrium count</option></select>' +
      actions(btn("prepare", "Build input")),
  );
  if (data.schema === "leancap.model/2") {
    $("page").innerHTML =
      '<div class="grid">' +
      from +
      card(
        "Find a suitable check",
        "<p>Choose a research question. Automatic selection tries a cycle, an equilibrium, energy decay and then a short solution interval.</p>" +
          '<label for="goal">Research question</label><select id="goal"><option value="auto">Which check fits this model?</option><option value="cycle">Is there a rotating cubic cycle?</option><option value="stability">Is the initial equilibrium stable?</option><option value="decay">Does a quadratic energy decay?</option><option value="segment">Can I prove short-time existence?</option><option value="interval">Can I bound the full trajectory?</option></select>' +
          '<div id="widthBox" hidden>' +
          input("targetWidth", "Maximum final interval width", "0.000001") +
          "</div>" +
          actions(
            btn("suggest", "Find check"),
            btn("automatic", "Run selected check", true),
          ) +
          '<p>Run replays applicable proofs with Lean. Full trajectories use adaptive Python interval arithmetic.</p><div id="plan" aria-live="polite"></div>',
      ) +
      "</div>";
  } else
    editCase(
      "Active input · " + active(),
      "The model above is a shortcut for creating a new input. Checks use only the JSON below.",
      from,
    );
  if ($("goal")) {
    const request = () => ({
      schema: "leandog.auto/2",
      model,
      goal: $("goal").value,
      width: $("targetWidth").value,
    });
    $("goal").onchange = () => {
      $("widthBox").hidden = $("goal").value !== "interval";
      $("plan").innerHTML = "";
    };
    $("targetWidth").oninput = () => {
      $("plan").innerHTML = "";
    };
    bind("suggest", async () => {
      const plan = await api("plan", request());
      $("plan").innerHTML =
        "<h3>" +
        esc(plan.method) +
        "</h3>" +
        (plan.case
          ? tag(plan.evidence) +
            "<p>" +
            esc(plan.scope) +
            "</p>" +
            btn("usePlan", "Inspect proposed input")
          : "") +
        (plan.attempts.length
          ? table(
              ["Attempt", "Reason", "Next step"],
              plan.attempts.map((a) => [a.method, a.reason, a.next]),
            )
          : "");
      bind("usePlan", () => load(plan.case));
    });
    bind("automatic", async () => {
      const d = request(),
        response = await api("check", d);
      setData(d);
      results = response;
      go(2);
    });
  }
  bind("prepare", async () => {
    const field = await api("field", model),
      m = $("method").value;
    const d = {
      schema:
        "leancap." + m + (["system", "spectrum"].includes(m) ? "/1" : "/2"),
      field,
    };
    if (["track", "energy", "variational"].includes(m))
      d.schema = "leandog." + m + "/2";
    if (m === "track")
      Object.assign(d, {
        initial: model.initial,
        step: "1/32",
        steps: 2,
        order: 2,
      });
    if (m === "variational")
      Object.assign(d, {
        initial: model.initial,
        time: "1/4",
        steps: 16,
        order: 9,
        bits: 96,
      });
    if (m === "picard")
      Object.assign(d, {
        initial: model.initial,
        time: "1/100",
        radius: "1/4",
      });
    if (m === "flow")
      Object.assign(d, {
        initial: model.initial,
        time: "1",
        steps: 40,
        order: 9,
        bits: 96,
      });
    if (m === "section")
      Object.assign(d, {
        interval: ["0.99", "1.01"],
        window: ["6.2", "6.4"],
        steps: 256,
        order: 9,
        bits: 96,
      });
    if (m === "spectrum") d.point = model.states.map(() => "0");
    if (m === "system") {
      d.equations = d.field;
      delete d.field;
    }
    setData(d);
    go(2);
  });
}
function comparePage() {
  const notes =
    "Each source needs a locator and an equilibrium point shared by the two fields. Check validates the individual spectra. Review symbolic and numerical differences separately.";
  editCase(
    "Paper and implementation",
    notes,
    card(
      "Import assignments",
      "<p>Supply plain text excerpts in Python, Julia, R, MATLAB or LaTeX. DOI values identify the source. They do not fetch a paper.</p>" +
        actions(
          btn("paste", "Enter source excerpts"),
          btn("gray", "Gray–Scott"),
          btn("chem", "Chemotaxis"),
        ),
    ),
    btn("fit", "Generate correction"),
  );
  for (const id of ["gray", "chem"])
    bind(id, async () => load(await api("example", id)));
  bind("fit", async () => {
    let d = await api("parse", $("case").value);
    const target = await api("pair", d);
    paired = d;
    setData(target);
    go(4);
  });
  bind("paste", sourcePage);
}
function sourcePage() {
  const part = (k, title) =>
    card(
      title,
      input(k + "loc", "Source locator", title + " · line 1") +
        '<label for="' +
        k +
        'lang">Language</label><select id="' +
        k +
        'lang">' +
        ["python", "latex", "matlab", "r", "julia"]
          .map((t) => "<option>" + t + "</option>")
          .join("") +
        "</select>" +
        input(k + "params", "Parameter names", "a") +
        '<label for="' +
        k +
        'file">Load a local text excerpt</label><input type="file" id="' +
        k +
        'file" accept=".txt,.py,.m,.R,.r,.jl,.tex">' +
        '<label for="' +
        k +
        'text">Excerpt</label><textarea rows="7" id="' +
        k +
        'text">a = ' +
        (k === "left" ? "1" : "-1") +
        "\ndx = a*x - y\ndy = x + a*y</textarea>",
    );
  $("page").innerHTML =
    card(
      "Source identification",
      '<div class="inputs">' +
        input("doi", "DOI", "") +
        input("states", "States", "x,y") +
        input("point", "Equilibrium", "0,0") +
        "</div>",
    ) +
    '<div class="grid">' +
    part("left", "Manuscript") +
    part("right", "Implementation") +
    "</div>" +
    btn("extract", "Extract and compare", true);
  for (const k of ["left", "right"])
    $(k + "file").onchange = () =>
      task(async () => {
        const f = $(k + "file").files[0];
        if (!f) return;
        if (f.size > 1000000) throw Error("Select an excerpt under 1 MB");
        $(k + "text").value = await f.text();
        $(k + "loc").value = f.name;
      });
  bind("extract", async () => {
    const split = (id) =>
      $(id)
        .value.split(",")
        .map((k) => k.trim())
        .filter(Boolean);
    const side = (k) => ({
      language: $(k + "lang").value,
      text: $(k + "text").value,
      locator: $(k + "loc").value,
      parameters: split(k + "params"),
    });
    const d = {
      schema: "leancap.sources/2",
      doi: $("doi").value,
      states: split("states"),
      point: split("point"),
      left: side("left"),
      right: side("right"),
    };
    const r = await api("preview", d);
    setData(d);
    results = r;
    go(3);
  });
}
function fitPage() {
  const intro = card(
    "Correction objective",
    "<p>Paired comparisons start with the observed range between values and exact coefficient agreement. Review the bounds, tolerance and weights. A structural difference may require an explicit repair family.</p>" +
      actions(
        btn("examplefit", "Gray–Scott repair"),
        btn("nonlinear", "Nonlinear search"),
        btn("structural", "Chemotaxis repair"),
      ),
  );
  if (
    [
      "leancap.reconcile/1",
      "leancap.search/2",
      "leancap.projection/1",
      "leancap.grid/1",
    ].includes(active())
  )
    editCase(
      "Optimization input",
      "Search can be inconclusive. A minimum is certified only within the stated feasible set.",
      intro,
    );
  else
    $("page").innerHTML =
      intro +
      card(
        "Start from a source pair",
        "<p>Choose Generate correction in Compare.</p>" +
          btn("pair", "Compare sources", true),
      );
  for (const [id, key] of [
    ["examplefit", "repair"],
    ["nonlinear", "search"],
    ["structural", "structural"],
  ])
    bind(id, async () => load(await api("example", key)));
  bind("pair", () => navigate(3));
}
function publishPage() {
  const check = !!results && Object.keys(results.logs || {}).length > 0;
  $("page").innerHTML =
    '<div class="grid">' +
    card("Active input · " + active(), pre(data)) +
    card(
      "Evidence bundle",
      "<p>" +
        tag(
          results?.report.status ||
            (active() === "leancap.model/2"
              ? "Numerical"
              : "No replay selected"),
        ) +
        "</p>" +
        (active() === "leancap.model/2"
          ? "<p>Includes Python, Julia, R and MATLAB solver functions plus ordered parameters and initial values.</p>"
          : "") +
        "<p>Download a ZIP with input, report, methods text, checksums and any applicable Lean sources. Verified exports rerun Lean. Use Explore for vector figures.</p>" +
        actions(
          btn("zip", check ? "Replay and export" : "Compute and export", true),
          btn("inspect", "Open reviewer"),
        ),
    ) +
    "</div>";
  bind("zip", async () => {
    const v = await api("export", data, { check });
    download(
      "LeanDog-evidence.zip",
      Uint8Array.from(atob(v.zip), (c) => c.charCodeAt(0)),
      "application/zip",
    );
  });
  bind("inspect", () => go(6));
}
function reviewPage() {
  $("page").innerHTML =
    '<div class="grid">' +
    card(
      "Review a ZIP",
      "<p>Checks the file inventory, regenerates statements and reruns applicable Lean proofs. Imported code is never executed. Matching results cannot establish authorship or validate a paper transcription.</p>" +
        btn("pick", "Select evidence ZIP", true),
    ) +
    (review
      ? card(
          "Recomputed result",
          "<p>" +
            tag(review.report.status) +
            "</p>" +
            pre(review) +
            btn("loadReviewed", "Inspect input"),
        )
      : card(
          "Review checklist",
          "<p>Check the model, the parameter values, each theorem and its hypotheses against the manuscript. Identify any unsupported claims.</p>",
        )) +
    "</div>";
  bind("pick", () => $("upload").click());
  bind("loadReviewed", () => load(review.input));
}
function batchPage() {
  $("page").innerHTML =
    card(
      "Case collection",
      "<p>Open a JSON array or edit the list below. Each case retains its own outcome. The initial examples are two previously curated reductions.</p>" +
        editor("collection", batch, 8) +
        actions(
          btn("batch", "Preview collection"),
          btn("verifyAll", "Run with Lean", true),
          btn("exportInput", "Save collection"),
        ),
    ) +
    (rows.length
      ? card(
          "Study results",
          "<p>" +
            rows.filter((r) => r.status === "unresolved").length +
            " unresolved of " +
            rows.length +
            '</p><div class="scroll">' +
            rows
              .map(
                (r, i) =>
                  '<div class="row actions">' +
                  tag(r.status) +
                  "<span>" +
                  esc(batch[i]?.doi || batch[i]?.schema || "Invalid input") +
                  "</span>" +
                  btn("case" + i, "Inspect " + (i + 1)) +
                  "</div>" +
                  (r.reason
                    ? pre(r.reason) + "<p>" + esc(r.next || "") + "</p>"
                    : ""),
              )
              .join("") +
            "</div>" +
            actions(
              btn("report", "Download results"),
              btn("summary", "Summary CSV"),
            ),
        )
      : "");
  for (const [id, check] of [
    ["batch", false],
    ["verifyAll", true],
  ])
    bind(id, async () => {
      const items = await api("parse", $("collection").value);
      const r = await api("batch", items, { check });
      batch = items;
      rows = r;
      go(7);
    });
  $("collection").oninput = () => {
    if (rows.length) {
      rows = [];
      $("page").lastElementChild.remove();
    }
  };
  bind("exportInput", () =>
    download("cases.json", fmt(JSON.parse($("collection").value))),
  );
  bind("report", () =>
    download(
      "study.json",
      fmt(rows.map((r, i) => ({ input: batch[i], ...r }))),
    ),
  );
  bind("summary", () =>
    download(
      "review.csv",
      [
        "case,status,classification_changed,parameter_changes",
        ...rows.map((r, i) =>
          [
            i + 1,
            r.status,
            r.report?.classification_changed ?? "",
            Object.keys(r.report?.parameter_changes || {}).length,
          ].join(","),
        ),
      ].join("\n"),
      "text/csv",
    ),
  );
  rows.forEach((_, i) => bind("case" + i, () => load(batch[i])));
}
$("workflow").onchange = () =>
  task(() => navigate([0, 3, 6, 7][$("workflow").selectedIndex]));
$("example").onchange = () =>
  task(async () => {
    const k = $("example").value;
    $("example").value = "";
    if (k)
      await load(
        k === "demo"
          ? structuredClone(demo)
          : k === "predator"
            ? structuredClone(predator)
            : await api("example", k),
      );
  });
$("guide").onclick = () => $("help").showModal();
$("open").onclick = () => $("upload").click();
$("save").onclick = () =>
  task(() =>
    download(
      "LeanDog-project.json",
      fmt(
        tab === 7
          ? JSON.parse($("collection").value)
          : $("case")
            ? JSON.parse($("case").value)
            : tab === 0
              ? readModel()
              : tab === 1
                ? model
                : data,
      ),
    ),
  );
$("upload").onchange = () =>
  task(async () => {
    const f = $("upload").files[0];
    $("upload").value = "";
    if (!f) return;
    if (f.size > 4000000) throw Error("File exceeds 4 MB");
    if (/\.zip$/i.test(f.name)) {
      review = null;
      go(6);
      const b = new Uint8Array(await f.arrayBuffer());
      let s = "";
      for (let i = 0; i < b.length; i += 8192)
        s += String.fromCharCode(...b.slice(i, i + 8192));
      review = await api("review", btoa(s));
      go(6);
    } else await load(await api("parse", await f.text()));
  });
task(() => runModel(model));
