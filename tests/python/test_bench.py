"""tools/bench.py: which cases it takes, what it says of a run, and what it calls slower. The runners themselves are run by tools/check_all.sh."""

import importlib.util
import json
import pathlib

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("bench", ROOT / "tools" / "bench.py")
bench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench)
GROUPS = bench.read_cases((ROOT / "benchmarks" / "cross" / "cases.txt").read_text())


def made(times, checks=None, tolerance=1e-9, **more):
    """A run with one case, `free1d n=8`, from {track: samples of each round}."""
    tracks = [{"track": name, "runtime": "a test", "tolerance": tolerance, "rows": [{"case": "free1d n=8", "calls": [1], "samples_ms": rounds, "check": (checks or {}).get(name, {"norm": 1.0})}]}
              for name, rounds in times.items()]
    return {"schema": bench.SCHEMA, "date": "2026-12-25T00:00:00", "machine": {"cpu": "a chip", "system": "a system"}, "policy": {"rounds": 3, "repeats": 1, "min_ms": 20}, "tracks": tracks} | more


def test_the_list_of_cases():
    assert set(GROUPS) == {"standard", "large"}
    every = [line for lines in GROUPS.values() for line in lines]
    assert len(every) == len(set(every))
    assert all("=" in setting for line in every for setting in line.split()[1:])


def test_choosing_cases():
    assert bench.chosen(GROUPS, "standard", [], []) == GROUPS["standard"]
    assert len(bench.chosen(GROUPS, "all", [], [])) == sum(map(len, GROUPS.values()))
    assert {line.split()[0] for line in bench.chosen(GROUPS, "standard", ["fluid", "bragg"], [])} == {"fluid", "bragg"}
    assert bench.chosen(GROUPS, "standard", ["none"], ["free2d  n=16 dt=0.1 steps=2"]) == ["free2d n=16 dt=0.1 steps=2"]
    for words, own in ((["no such thing"], []), (["none"], []), ([], ["nothing n=1"]), ([], ["free2d 16"]), ([], [""])):
        with pytest.raises(SystemExit):
            bench.chosen(GROUPS, "standard", words, own)


def test_a_change_counts_only_beyond_the_noise():
    def word(before, after):
        [(*_, said)] = bench.compare(made({"js": before}), made({"js": after}), 0.15)
        return said

    quiet = [[1.0], [1.01], [0.99]]
    assert word(quiet, quiet) == ""
    assert word(quiet, [[1.5], [1.51], [1.49]]) == "slower"
    assert word([[1.5], [1.51], [1.49]], quiet) == "faster"
    assert word(quiet, [[1.1], [1.11], [1.12]]) == "", "less than the threshold"
    assert word([[1.0], [3.0], [3.0]], [[1.0], [1.01], [0.99]]) == "", "the best round is what counts"
    assert word(quiet, [[1.5], [1.6], [1.0]]) == "", "one round was as fast as before"
    assert word([[1, 1, 1, 1, 9]], [[2, 2, 2, 2, 1]]) == "slower", "with one round, the middle half of its samples"
    assert bench.compare(made({"js": quiet}), made({"rust": quiet}), 0.1) == []


def test_tracks_that_do_not_agree_are_named():
    times = {"python": [[1.0]], "js": [[2.0]]}
    assert bench.disagreements(made(times)) == []
    assert bench.disagreements(made(times, {"js": {"norm": 1 + 1e-12}})) == []
    [said] = bench.disagreements(made(times, {"js": {"norm": 1.001}}))
    assert "norm is 1.001 in js" in said
    assert len(bench.disagreements(made(times, {"js": {"norm": float("nan")}}))) == 1
    assert "do not agree" in bench.table(made(times, {"js": {"norm": 1.001}}))


def test_each_round_is_checked():
    done, lines = {}, ["free1d n=8"]

    def gather(name, norm, tolerance=bench.DOUBLE, *, turn=None):
        bench.gather(done, name, tolerance, lines, {"runtime": "test", "rows": [
            {"line": 0, "calls": 1, "samples_ms": [1], "check": {"norm": norm}}]}, turn=turn)

    def result(rounds=2):
        return {"policy": {"rounds": rounds}, "tracks": list(done.values())}

    gather("python", 1.0)
    gather("js", 1.0)
    gather("python", 1.0)
    gather("js", 0.5)
    [said] = bench.disagreements(result())
    assert "round 2" in said and "norm is 0.5 in js" in said
    assert done["js"]["rows"][0]["check"] == {"norm": 1.0}
    done["js"]["rows"][0]["checks"][1]["norm"] = 1.0
    assert bench.disagreements(result()) == []

    # A failed value even in the reference track, or alone, is not agreement.
    done["python"]["rows"][0]["checks"][1]["norm"] = float("inf")
    assert "not finite in python" in bench.disagreements(result())[0]
    assert bench.disagreements({"tracks": [done["python"]]})
    done["python"]["rows"][0]["checks"][1]["norm"] = 1.0

    # A single-precision track keeps its wider tolerance in every round.
    gather("gpu", 1.0, bench.SINGLE)
    gather("gpu", 1.0 + 1e-6, bench.SINGLE)
    assert bench.disagreements(result()) == []
    done["gpu"]["rows"][0]["checks"][1]["norm"] = 1.0 + 1e-4
    assert "round 2" in bench.disagreements(result())[0]
    done["gpu"]["rows"][0]["checks"][1]["norm"] = 1.0
    assert bench.disagreements(result(3))  # an absent later round is a failure



def test_the_table():
    text = bench.table(made({"python": [[4.0], [4.0], [4.0]], "js": [[2.0], [2.0], [3.0]]}))
    assert "| free1d n=8 | 4.00 | **2.00** +50% |" in text
    assert "a chip" in text


def test_files(tmp_path, capsys):
    a, b, other = (tmp_path / name for name in ("a.json", "b.json", "other.json"))
    a.write_text(json.dumps(made({"js": [[1.0], [1.0], [1.0]]})))
    b.write_text(json.dumps(made({"js": [[2.0], [2.0], [2.0]]}, machine={"cpu": "another"})))
    other.write_text("[]")
    assert bench.main(["compare", str(a), str(b)]) == 0
    said = capsys.readouterr().out
    assert "two machines" in said and "1 are slower" in said
    assert bench.main(["compare", str(a), str(b), "--fail"]) == 1
    assert bench.main(["show", str(a)]) == 0
    with pytest.raises(SystemExit):
        bench.main(["show", str(other)])
