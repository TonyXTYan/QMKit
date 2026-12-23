"""Runs the Python examples in the documentation and compares every value that a comment states.

    python3 tests/docs/examples.py [MODULE]      MODULE: qmkit (default) or qmkit_rs, which then stands in for qmkit

The blocks of a page run in order and share their names, as a reader would run them. In a line such as

    well.energy(1)        # 4.9348  in units of ...

the comment starts with the value, to as many digits as it states. Two spaces, a comma and a word, or the end of the line close it. A block that imports
a package which is not installed is left out, and said to be.
"""

import ast
import cmath
import importlib
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
NUMBER = re.compile(r"[-+]?\d+(?:\.\d+)?(?:e[-+]?\d+)?")
OTHER = {"qmkit": "qmkit_rs", "qmkit_rs": "qmkit"}


def flat(v):
    if isinstance(v, dict):
        return [x for key in v for x in flat(v[key])]
    if hasattr(v, "tolist"):
        v = v.tolist()
    if isinstance(v, (list, tuple)):
        return [x for item in v for x in flat(item)]
    return [v.real, v.imag] if isinstance(v, complex) else [v]


def agree(value, stated):
    """Whether the value rounds to what is stated, within one unit of the last digit given."""
    got = flat(value)
    if any(isinstance(v, (str, bool)) for v in got):
        want = ast.literal_eval(stated)
        return want == (list(value) if isinstance(want, list) else value)
    if isinstance(value, dict):
        stated = re.sub(r'"\w+":', "", stated)
        if "{" not in stated:
            return False
    want = NUMBER.findall(stated)
    if len(want) != len(got):
        return False
    for v, text in zip(got, want):
        mantissa, _, power = text.partition("e")
        unit = 10.0 ** (int(power or 0) - len(mantissa.partition(".")[2]))
        if not (cmath.isfinite(v) and abs(v - float(text)) <= 0.51 * unit * (1 + 1e-9)):
            return False
    return True


def blocks(text, lang):
    for m in re.finditer(rf"^```{lang}(?: \w+)?\n(.*?)^```$", text, re.S | re.M):
        yield text.count("\n", 0, m.start(1)) + 1, m.group(1)


def main(module="qmkit"):
    qm = importlib.import_module(module)
    values = ran = 0
    wrong = []
    for page in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md")), *sorted((ROOT / "spec").glob("*.md"))]:
        names, name = {}, page.relative_to(ROOT)
        sys.modules["qmkit"] = qm
        if module == "qmkit":
            sys.modules.pop("qmkit_rs", None)
        for line, code in blocks(page.read_text(), "python"):
            if name.name == "design.md":      # a sketch of what is planned
                continue
            if name.name == "conventions.md":
                names.setdefault("qm", qm)
            tree = ast.parse(code)
            needs = [a.name for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom)) for a in (n.names if isinstance(n, ast.Import) else [ast.alias(n.module)])]
            missing = [n for n in needs if n.split(".")[0] != "qmkit_rs" or module == "qmkit_rs" if not available(n)]
            if missing or (module == "qmkit" and "qmkit_rs" in needs):
                print(f"left out {name}:{line}, which needs {', '.join(missing) or 'qmkit_rs'}")
                continue
            lines = code.split("\n")
            ran += 1
            for node in tree.body:
                text = lines[node.end_lineno - 1][node.end_col_offset:]
                stated = re.match(r"""\s*# ("[^"]*"|.+?)(?:  |, (?=[a-z])|$)""", text)
                where = f"{name}:{line + node.end_lineno - 1}"
                try:
                    if not isinstance(node, ast.Expr):
                        exec(compile(ast.Module([node], []), where, "exec"), names)
                        continue
                    value = eval(compile(ast.Expression(node.value), where, "eval"), names)
                except Exception as e:
                    wrong.append(f"{where}: {type(e).__name__}: {e}")
                    continue
                if not stated:
                    continue
                values += 1
                if not agree(value, stated.group(1).strip()):
                    wrong.append(f"{where}: {ast.unparse(node)} is {value!r}, not {stated.group(1)}")
    print(f"{module}: {values} values in {ran} examples, {len(wrong)} wrong")
    for w in wrong:
        print(f"  {w}")
    return 1 if wrong or not values else 0


def available(name):
    try:
        importlib.import_module(name)
    except ImportError:
        return False
    return True


if __name__ == "__main__":
    raise SystemExit(main(*sys.argv[1:]))
