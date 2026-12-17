"""Every row of oracle/oracle.csv, on every track."""

import csv
import json
import math
import pathlib

import pytest

ROWS = list(csv.DictReader((pathlib.Path(__file__).resolve().parents[2] / "oracle" / "oracle.csv").open()))


def _mp(p, *keys):
    return {k: p[k] for k in keys if k in p}


def evaluate(qm, func, p):
    mh = _mp(p, "m", "hbar")
    if func.startswith("units."):
        _, system, field = func.split(".")
        return getattr(getattr(qm.units, system), field)
    match func:
        case "infinite.energy":
            return qm.wells.infinite(p["L"], **mh).energy(p["n"])
        case "infinite.sigma_x":
            return qm.wells.infinite(p["L"]).sigma_x(p["n"])
        case "infinite.sigma_p":
            return qm.wells.infinite(p["L"], **mh).sigma_p(p["n"])
        case "infinite.x_matrix":
            return qm.wells.infinite(p["L"]).x_matrix(p["i"], p["j"])
        case "infinite.psi":
            return qm.wells.infinite(p["L"]).psi(p["n"], p["x"])
        case "infinite.uncertainty":
            w = qm.wells.infinite(p["L"])
            return w.sigma_x(p["n"]) * w.sigma_p(p["n"])
        case "harmonic.energy":
            return qm.wells.harmonic(p["omega"], **mh).energy(p["n"])
        case "harmonic.sigma_x":
            return qm.wells.harmonic(p["omega"], **mh).sigma_x(p["n"])
        case "harmonic.psi":
            return qm.wells.harmonic(p["omega"], **mh).psi(p["n"], p["x"])
        case "harmonic.x_matrix":
            return qm.wells.harmonic(p["omega"], **mh).x_matrix(p["i"], p["j"])
        case "superpose_harmonic.mean_x":
            return qm.superpose(qm.wells.harmonic(p["omega"]), p["coeffs"]).mean_x(p["t"])
        case "finite.count":
            return qm.wells.finite(p["V0"], p["a"], **mh).count
        case "finite.energy":
            return qm.wells.finite(p["V0"], p["a"], **mh).bound_states()[p["n"] - 1]["E"]
        case "finite.psi":
            return qm.wells.finite(p["V0"], p["a"], **mh).psi(p["n"], p["x"])
        case "barrier.T":
            return qm.scatter.barrier(p["V0"], p["a"]).T(p["E"])
        case "barrier.T_wide":
            return qm.scatter.barrier(p["V0"], p["a"]).T_wide(p["E"])
        case "well.T":
            return qm.scatter.well(p["V0"], p["a"]).T(p["E"])
        case "step.T":
            return qm.scatter.step(p["V0"]).T(p["E"])
        case "piecewise.T":
            return qm.scatter.piecewise(p["edges"], p["V"]).solve(p["E"]).T
        case "gaussian.sigma":
            return qm.packets.free_gaussian(p["sigma0"], **mh).sigma(p["t"])
        case "gaussian.psi_re" | "gaussian.psi_im":
            g = qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"], **mh)
            v = g.psi(p["x"], p["t"])
            return v.real if func.endswith("re") else v.imag
        case "gaussian.phi_re" | "gaussian.phi_im":
            v = qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"]).phi(p["k"])
            return v.real if func.endswith("re") else v.imag
        case "box.phi":
            return qm.fourier.box(p["a"]).phi(p["k"])
        case "box.series_coeff":
            return qm.fourier.box(p["a"]).series_coeff(p["n"], p["L"])
        case "superpose.mean_energy":
            return qm.superpose(qm.wells.infinite(p["L"]), p["coeffs"]).mean_energy
        case "superpose.delta_energy":
            return qm.superpose(qm.wells.infinite(p["L"]), p["coeffs"]).delta_energy
        case "superpose.mean_x":
            return qm.superpose(qm.wells.infinite(p["L"]), p["coeffs"]).mean_x(p["t"])
    raise KeyError(func)


@pytest.mark.parametrize("row", ROWS, ids=[r["id"] for r in ROWS])
def test_oracle(qm, row):
    got = float(evaluate(qm, row["func"], json.loads(row["params"])))
    want = float(row["expected"])
    tol = float(row["atol"]) + float(row["rtol"]) * abs(want)
    assert abs(got - want) <= tol, f"got {got!r}, want {want!r} (diff {got - want:.3e}, tol {tol:.1e})"


def test_every_function_is_covered():
    assert {r["func"].split(".")[0] for r in ROWS} >= {"infinite", "finite", "barrier", "well", "step", "piecewise",
                                                        "gaussian", "box", "superpose", "units"}
    assert not math.isnan(len(ROWS))
