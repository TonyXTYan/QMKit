"""Makes demos/parts/meter-labels.js: the words and formulas on the plots of the quantum measurement lab, set by LaTeX and kept as outlines.

    python3 tools/meter_labels.py        needs pdflatex and pdftocairo, which nothing else here does

A canvas, a worker, an SVG and a film can all draw them, and none has to load a typesetter. Lengths are in 1/64 of a point, at 10 points to the em.
"""
import json
import subprocess
import tempfile
from pathlib import Path
from xml.etree import ElementTree

T = lambda words: r"\text{" + words + "}"
LABELS = {
    **{s: s for s in "0123456789.-+=/"},
    "%": r"\%", "pm": r"\pm", " ": r"\,", 
    "x": "x", "y": "y", "z": "z", "n": "n", "q": r"q_\vartheta", "t": "t/T", 
    "Jz": "J_z", "Jx": "J_x", "<Jz>": r"\langle J_z\rangle", "<Jx>": r"\langle J_x\rangle",
    "p(y)": "p(y)", "p(q)": r"p(q_\vartheta)", "p(n)": "p(n)", "P(Jz)": "P(J_z)", "P(Jx)": "P(J_x)",
    "+W": "W>0", "-W": "W<0", "|y>": r"|y\rangle", "|q>": r"|q_\vartheta\rangle", "|n>": r"|n\rangle",
    "I": r"I=\mathrm{d}Y/\mathrm{d}t",
    "dYz": r"\mathrm{d}Y=2\sqrt{\eta\kappa}\,\langle J_z\rangle\,\mathrm{d}t+\mathrm{d}W",
    "dYx": r"\mathrm{d}Y=2\sqrt{\eta\kappa}\,\langle J_x\rangle\,\mathrm{d}t+\mathrm{d}W",
    "nL": r"n_\mathrm{L}", "nR": r"n_\mathrm{R}", "L": r"\mathrm{L}", "R": r"\mathrm{R}",
    "Before": T("Before"), "Entangled": T("Entangled"), "Measured": T("Measured"),
    "none": T("not read yet"), "waits": T("no pulse sent yet"),
    "exact": T("Pulse by pulse"), "limit": T("Continuous limit"),
    "before": T("before"), "after": T("after"), "fit": T("linear fit"), "estimate": T("estimate"), "kalman": T("Kalman"), "state": T("state"), "limits": T("limit"),
    "one": T("one pulse"), "average": T("average"), "line": T("straight line"), 
    "running": T("average of the current"), "alone": T("one pulse alone"), "curve": T("mean"), "width": T("width"), "light alone": T("light alone"), "fits": T("fits"), "nothing fits": T("beyond every mean reading"),
    "Jest": r"J_\mathrm{est}", "Jest=": r"J_\mathrm{est}=\frac{y}{\sqrt{2}\,\alpha\varphi}", "Jest:": r"J_\mathrm{est}=m_0+\frac{q-\bar q(m_0)}{\bar q\,'(m_0)}", "bent": r"\langle q\rangle_m=q", "bent y": r"\langle y\rangle_m=y", ",": ",\\ ",
    "dJz": r"\Delta J_z", "dJx": r"\Delta J_x", "dJest": r"\Delta J_\mathrm{est}", "corrz": r"\mathrm{corr}(J_\mathrm{est},J_z)", "corrx": r"\mathrm{corr}(J_\mathrm{est},J_x)",
    "errorz": r"\Delta(J_z-J_\mathrm{est})", "errorx": r"\Delta(J_x-J_\mathrm{est})",
    "integral": r"\frac{1}{2\sqrt{\eta\kappa}\,t}\int_0^t I\,\mathrm{d}t'", "=integral": r"=\frac{1}{2\sqrt{\eta\kappa}\,t}\int_0^t I\,\mathrm{d}t'",
    "next": T("next pulse"), "unsent": T("not sent yet"), "phase of": T("phase of ") + r"\rho_{mm'}", "bits": T("bits"), "phi": r"\varphi", "theta": r"\vartheta", "o": r"^\circ", "now": T("as set"), "most": T("most telling"), "ceiling": r"\frac12\log_2(1+4\alpha^2)",
    "unfit": T("only for a quadrature of light that is turned or pushed"), "m": "m", "m'": "m'", "rho": r"\rho_{mm'}", "purity": r"\mathrm{Tr}\,\rho^2",
    "pulse": T("Pulse"), "source": T("laser"), "detector": T("detector"),
}
SOURCE = r"""\documentclass{article}
\usepackage{amsmath}
\usepackage[paperheight=200cm,textheight=190cm,textwidth=14cm]{geometry}
\pagestyle{empty}
\begin{document}
\setlength{\baselineskip}{24pt}
"""
# A zero on either side gives the baseline, and the width with its bearings.
for tex in LABELS.values():
    SOURCE += r"\noindent 0$" + tex + r"$0\par" + "\n"

with tempfile.TemporaryDirectory() as folder:
    Path(folder, "labels.tex").write_text(SOURCE + r"\end{document}")
    subprocess.run(["pdflatex", "-interaction=batchmode", "labels.tex"], cwd=folder, check=True, stdout=subprocess.DEVNULL)
    subprocess.run(["pdftocairo", "-svg", "labels.pdf", "labels.svg"], cwd=folder, check=True)
    svg = ElementTree.parse(Path(folder, "labels.svg")).getroot()

units = lambda v: round(float(v) * 64)
paths = {}
for g in svg.findall(".//{*}defs//{*}g[@id]"):
    path = g.find("{*}path")
    if path is not None:
        paths["#" + g.get("id")] = [t if t in "MLCZ" else units(t) for t in path.get("d").split()]

lines = []
left = None
for use in svg.findall(".//{*}use"):
    x, y = units(use.get("x")), units(use.get("y"))
    left = x if left is None else left
    if x == left:
        lines.append([])
    lines[-1].append((next(v for k, v in use.attrib.items() if k.endswith("href")), x, y))
assert len(lines) == len(LABELS), (len(lines), len(LABELS))

keys = list(paths)
zero = lines[0][1][1] - lines[0][0][1]  # the first label is a 0 between two others
start = [line[0][1] + zero for line in lines]
formulae = {name: [line[-1][1] - a, [[keys.index(k), x - a, y - line[0][2]] for k, x, y in line[1:-1]]] for name, line, a in zip(LABELS, lines, start)}
for rule in svg.findall(".//{*}path[@stroke-width]"):  # the bar of a root is a line of its own
    a, _, _, _, x, y = map(float, rule.get("transform")[7:-1].split(","))
    at = min(range(len(lines)), key=lambda i: abs(lines[i][0][2] - units(y) - 400))
    formulae[list(LABELS)[at]].append([units(x) - start[at], units(y) - lines[at][0][2], units(a * float(rule.get("d").split()[4])), units(rule.get("stroke-width"))])

target = Path(__file__).resolve().parents[1] / "demos/parts/meter-labels.js"
with target.open("w") as out:
    print("// Made by tools/meter_labels.py. Each outline is a letter, and each formula its width, its letters with their places, and the bar of a root.", file=out)
    for name, data in (("outlines", list(paths.values())), ("formulae", formulae)):
        print(f"export const {name} = " + json.dumps(data, separators=(",", ":")) + ";", file=out)
print(len(paths), "letters,", target.stat().st_size // 1024, "KB")
