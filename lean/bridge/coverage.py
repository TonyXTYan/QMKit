"""Is every public function of the library in lean/coverage.md, and does every theorem that it and lean/standard-model.md name exist? Needs Python alone. compare.py runs it too."""

import ast
import os
import re
import sys

top = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")


def public(module):
    """The public functions, classes and methods of a file, as `f`, `C` and `C.m`."""
    with open(module, encoding="utf-8") as file:
        tree = ast.parse(file.read())
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and not node.name.startswith("_"):
            methods = [f"{node.name}.{m.name}" for m in getattr(node, "body", []) if isinstance(m, ast.FunctionDef) and not m.name.startswith("_") and isinstance(node, ast.ClassDef)]
            yield from methods or [node.name]


def theorems(folder):
    """The last part of the name of every theorem, by file."""
    found = {}
    for name in os.listdir(folder):
        if name.endswith(".lean"):
            with open(os.path.join(folder, name), encoding="utf-8") as file:
                found[name[:-5]] = {t.split(".")[-1] for t in re.findall(r"^(?:private )?(?:theorem|lemma) ([\w.']+)", file.read(), re.M)}
    return found


def missing():
    """What is not as it should be, one line each."""
    with open(os.path.join(top, "lean", "coverage.md"), encoding="utf-8") as file:
        page = file.read()
    with open(os.path.join(top, "docs", "proofs.md"), encoding="utf-8") as file:
        other = file.read()
    known, sections = theorems(os.path.join(top, "lean", "QMKitChecks")), dict(re.findall(r"^## (.+?)\n(.*?)(?=^## |\Z)", page, re.M | re.S))
    folder = os.path.join(top, "python", "qmkit")
    for name in sorted(os.listdir(folder)):
        if name.endswith(".py") and not name.startswith("_"):
            here = {token for line in sections.get(name[:-3], "").splitlines() if line.startswith("|") for token in re.findall(r"`([\w.]+)`", re.split(r"(?<!\\)\|", line)[1])}
            for f in public(os.path.join(folder, name)):
                if f not in here:
                    yield f"{name[:-3]}.{f} is not in lean/coverage.md"
    for line in page.splitlines():
        cells = re.split(r"(?<!\\)\|", line)
        if len(cells) != 5 or cells[3].strip() in ("Theorem", "---"):
            if line.startswith("|") and len(cells) != 5:
                yield f"not three columns: {line[:80]}"
            continue
        named = re.findall(r"`([\w.']+)`", cells[3])
        if not named:
            yield f"no theorem: {line[:80]}"
        for t in named:
            if "." not in t and f"`{t}`" not in other:
                yield f"{t} is not in docs/proofs.md"
            elif "." in t and t.split(".", 1)[1] not in known.get(t.split(".")[0], ()):
                yield f"{t} is not in lean/QMKitChecks"
    with open(os.path.join(top, "lean", "standard-model.md"), encoding="utf-8") as file:
        for name, t in re.findall(r"`([A-Z]\w+)\.([\w']+)`", file.read()):
            if t not in known.get(name, ()):
                yield f"{name}.{t} is not in lean/QMKitChecks"


if __name__ == "__main__":
    wrong = list(missing())
    print("\n".join(wrong) or "Every public function is in lean/coverage.md, and every theorem named there and in lean/standard-model.md exists")
    sys.exit(bool(wrong))
