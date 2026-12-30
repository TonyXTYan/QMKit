"""Every row of oracle/oracle.csv, on every track."""

import csv
import json
import math
import pathlib

import numpy as np
import pytest

ROWS = list(csv.DictReader((pathlib.Path(__file__).resolve().parents[2] / "oracle" / "oracle.csv").open()))


def _mp(p, *keys):
    return {k: p[k] for k in keys if k in p}


def _table(m):
    return np.array(m["re"]) + 1j * np.array(m["im"])


def _state(rows):
    return np.array(rows) @ [1, 1j]


def _small(qm, func, p):
    """Of the modules on small systems: `func` without its _re or _im, and a value that may be complex."""
    at = tuple(p["at"]) if isinstance(p.get("at"), list) else p.get("at")
    module, name = func.split(".", 1)
    if module == "matrix":
        if name == "evolve":
            return qm.matrix.evolve(_table(p["H"]), _state(p["psi"]), p["t"], p["hbar"])[at]
        out = qm.matrix.eigh(_table(p["H"]))
        return out["values"][p["level"]] if name == "eigh.value" else out["vectors"][at, p["level"]]
    if module == "density":
        if name == "reduce":
            return qm.density.reduce(_state(p["psi"]), p["dims"], p["keep"])[at]
        if name == "concurrence":
            return qm.density.concurrence(_state(p["psi"]))
        return getattr(qm.density, name)(_table(p["rho"]), **_mp(p, "base"))
    if module == "lindblad":
        H, jumps = _table(p["H"]), [_table(L) for L in p["jumps"]]
        if name == "evolve":
            return qm.lindblad.evolve(H, jumps, _table(p["rho"]), [p["t"]], p["hbar"])[0][at]
        if name == "steady":
            return qm.lindblad.steady(H, jumps, p["hbar"])[at]
        if name.startswith("monitor"):
            watch = qm.lindblad.monitor(H, jumps, p["dt"], p["efficiency"], [_table(F) for F in p["drives"]], p["hbar"])
            out = watch.step(_state(p["psi"]) if "psi" in p else _table(p["rho"]), p["noise"], p["drive"])
            if name == "monitor.record":
                return out["record"][at]
            return out["state"][at[0]] * np.conj(out["state"][at[1]]) if "psi" in p else out["state"][at]
        draws = iter(p["draws"])
        return qm.lindblad.trajectory(H, jumps, _state(p["psi"]), [8.0], lambda: next(draws, 0.0))["clicks"][p["click"]][name[6:]]
    if module == "fock":
        if name.startswith("beat_weight."):
            return qm.fock.beat_weight(**p)[name.split(".")[1]]
        if name == "poisson":
            return qm.fock.poisson(p["mean"], p["n"])
        beam = name.startswith("beam")
        out = qm.fock.beam_splitter(_state(p["psi"]), p["sizes"], p["theta"], p["phase"]) if beam else qm.fock.coherent(complex(*p["alpha"]), p["size"])
        return out["lost"] if name.endswith("lost") else out["psi"][at[0] * p["sizes"][1] + at[1] if beam else at]
    atom = qm.cavity.jaynes_cummings(p["g"], p["delta"], p["hbar"])
    return atom.levels(p["n"])[p["upper"]] if name == "level" else atom.excited(qm.fock.coherent(p["alpha"], p["size"])["psi"], p["t"])


def _cooled(qm, name, p):
    """Of atoms in six beams of light."""
    more = {k: v for k, v in p.items() if k not in ("position", "velocity", "beam", "axis")}
    if name.startswith("coldest"):
        return qm.cooling.coldest(**more)[name[8:]]
    trap = qm.cooling.trap(**more)
    if name == "rates":
        return trap.rates(p["position"], p["velocity"])[p["beam"]]
    return trap.force(p["position"], p["velocity"])[p["axis"]] if name == "force" else getattr(trap, name)


def _watched(qm, name, p):
    """Of an oscillator that is watched and steered."""
    atom = qm.feedback.oscillator(p["strength"], p["efficiency"], p["heating"], p["omega"], p["m"], p["hbar"])
    if name.startswith("step"):
        out = atom.stepper(p["dt"]).step(dict(zip(("x", "p", "xx", "pp", "xp"), p["state"])), p["noise"], p["force"])
        return out["record"] if name == "step.record" else out["state"][p["of"]]
    v = getattr(atom.control(p["gain"], p["stiffness"]), name[8:]) if name.startswith("control") else getattr(atom, name)
    return v[p["of"]] if "of" in p else v


def _fluid(qm, name, p):
    """Of a flat quantum fluid."""
    if name.startswith("vortex_pair."):
        return qm.fluid.vortex_pair(**p)[name.split(".")[1]]
    if name.startswith("damped_mode."):
        return qm.fluid.damped_mode(**p)[name.split(".")[1]]
    if name.startswith("flat"):
        return qm.fluid.flat(p["a"], p["omega"], p["m"], p["hbar"])[name[5:]]
    if name == "box":
        return qm.fluid.box(qm.Grid2D.periodic(p["n"], p["length"]), p["side"], p["height"], p["edge"])[tuple(p["at"])]
    if name.startswith("worldlines."):
        result = qm.fluid.worldlines(**p)
        key = name.split(".")[1]
        if key == "points":
            return sum(map(len, result["paths"]))
        if key == "dt":
            return sum(path[-1][2] - path[0][2] for path in result["paths"])
        return len(result[key])
    if name.startswith("next_gap."):
        return qm.fluid.next_gap(**p)[name.split(".")[1]]
    if name.startswith(("link.", "nearest.")):
        method, field = name.split(".")
        links = getattr(qm.fluid, method)(**p)["links"]
        return len(links) if field == "count" else links[0][field]
    psi = _table(p["psi"]) if "psi" in p else np.zeros((8, 4))
    gas = qm.fluid.gas(qm.Grid2D.periodic(psi.shape, p["length"]), p["g"], p["density"], p["m"], p["hbar"])
    V, loop = (np.array(p[key]) if key in p else None for key in ("V", "loop"))
    if name.startswith("motion."):
        return gas.motion(psi)[name[7:]]
    if name.startswith("spectra_at"):
        return gas.spectra_at(psi, p["k"], np.array(p["inside"]))[name[11:]][0]
    if name.startswith("spectra"):
        return gas.spectra(psi, np.array(p["inside"]))[name[8:]][p["ring"]]
    if name.startswith("flux"):
        return gas.flux(psi, [p["scale"]], V, loop)[name[5:]][0]
    if name.startswith("vortices"):
        found = gas.vortices(psi)
        return len(found) if name == "vortices.count" else found[p["at"]][name[9:]]
    if name.startswith("bogoliubov."):
        return gas.bogoliubov(p["k"])[name.removeprefix("bogoliubov.")]
    match name:
        case "frequency":
            return gas.frequency(p["k"])
        case "fastest_fading":
            return gas.fastest_fading(p["k"], p["time"])
        case "energy":
            return gas.energy(psi, V)
        case "imprint":
            return gas.imprint(psi, p["vortices"], p["side"])[tuple(p["at"])]
        case "settle":
            return gas.settle(psi, V, p["time"])[tuple(p["at"])]
        case "loop":
            watch = gas.loop(lambda k: p["rate"] * math.exp(-k * k), p["time"], p["most"])
            density = np.abs(psi) ** 2
            assert not np.any(watch.look(density))
            return watch.look(density + np.array(p["change"]))[tuple(p["at"])]
    return getattr(gas, name)


def _field(qm, name, p):
    """Of a free field. `particle.psi` comes back complex."""
    f = qm.field.scalar(p["mass"], p["c"], p["hbar"])
    name, _, part = name.partition(".")
    if name in ("gap", "frequency", "velocity"):
        return getattr(f, name)(p["k"]) if "k" in p else f.gap
    given = [np.array(p[key]) for key in ("phi", "pi", "normals") if key in p] + ([np.array(p["psi"]) @ [1, 1j]] if "psi" in p else [])
    out = getattr(f, name)(*given, qm.Grid.periodic(p["n"], p["length"], p["center"]), *([p["t"]] if "t" in p else []))
    return (out[part] if part else out)[p["at"]] if "at" in p else out


def _several(qm, func, p):
    """Of condensates on a line, coupled levels and bosons on sites."""
    module, name = func.split(".", 1)
    if module == "condensate1d":
        out = qm.solve1d.condensate(np.array(p["V"]), qm.Grid.periodic(len(p["V"]), p["length"]), p["g"], **_mp(p, "m", "hbar"))[name]
        return out[p["at"]] if name == "psi" else out
    if module == "coupled1d":
        V = [[np.array(e) if isinstance(e, list) else e for e in row] for row in p["V"]]
        steps = qm.evolve1d.coupled(qm.Grid.periodic(len(p["start"][0]), p["length"]), V, p["dt"], p["g"], p["m"], p["hbar"])
        return steps.step(p["start"], p["steps"])[p["level"], p["at"]]
    if module == "levels":
        terms = [_table(T) for T in p["terms"]]

        def H(x):
            return sum(T * x**k for k, T in enumerate(terms))
        if name == "evolve":
            return qm.levels.evolve(H, _state(p["psi"]), [p["t"]], p["hbar"])[0, p["at"]]
        out = qm.levels.follow(H, p["values"])
        return out["values"][p["place"], p["line"]] if name.endswith("value") else out["vectors"][p["place"]][p["at"], p["line"]]
    if name == "lobe":
        return qm.hubbard.lobe(p["mu"], p["filling"])
    chain = qm.hubbard.chain(**{k: p[k] for k in ("atoms", "sites", "J", "U", "ring", "hbar")})
    if name in ("evolve", "numbers"):
        psi = chain.evolve(np.eye(len(chain.states))[0], p["t"])
        return psi[p["at"]] if name == "evolve" else chain.numbers(psi)[p["site"]]
    out = chain.ground()
    match name:
        case "energy":
            return out["energy"]
        case "ground":
            return out["psi"][p["at"]]
        case "variance":
            return chain.variance(out["psi"])[p["site"]]
        case "coherence":
            return chain.coherence(out["psi"])[tuple(p["at"])]
    return chain.momentum(out["psi"], p["k"])


def _perturbed(qm, name, p):
    """Of perturbation theory."""
    H0, V = _table(p["H0"]), _table(p["V"])
    if name.startswith("mixing"):
        out = qm.perturb.mixing(H0, V, p["level"])
        return out["parts"][p["at"]] if name == "mixing.part" else abs(out["amplitudes"][p["at"]]) ** 2
    series = qm.perturb.expand(H0, V, p["level"], p["order"], p.get("within", 0.0))
    if name.startswith("radius"):
        return qm.perturb.radius(series.energies)[name[7:]]
    if name.startswith("at."):
        out = series.at(p["strength"], p["upto"])
        return out["values"][p["line"]] if name == "at.value" else abs(out["vectors"][p["row"], p["line"]]) ** 2
    return series.energies[p["k"]] if name == "expand.energy" else getattr(series, name[7:])[p["k"]][tuple(p["at"])]


def _system(qm, given):
    """A unit system from its name, or from a list such as ["recoil", 87, 8, "LAB_ATOM"]. Anything else is a unit."""
    if isinstance(given, list):
        return getattr(qm.units, given[0])(*[_system(qm, g) for g in given[1:]])
    return getattr(qm.units, given) if given in ("SI", "EV_NM_FS", "ATOMIC", "LAB_ATOM") else given


def _around(qm, func, p):
    """Of what goes around a formula: units, errors and conventions."""
    module, name = func.split(".", 1)
    if name == "convert":
        return getattr(qm, module).convert(p["value"], p["quantity"], _system(qm, p["from"]), _system(qm, p["to"]))
    if module == "uncertainty":
        f = {"well": lambda L, m: qm.wells.infinite(L, m).energy(1), "tunnel": lambda V0, a: qm.scatter.barrier(V0, a).T(1.0), "sum": lambda x, y: x + 2 * y,
             "product": lambda x, y: x * y, "cubic": lambda x, y: x**3 + y**2}[p["f"]]
        errors = qm.uncertainty.covariance(p["errors"], [[1, p["correlation"]], [p["correlation"], 1]]) if p["correlation"] else p["errors"]
        draws = iter(p.get("draws", []))
        got = qm.uncertainty.propagate(f, p["values"], errors, random=lambda: next(draws), **_mp(p, "method", "samples"))[name]
        return got[p["at"]] if "at" in p else got
    if name.startswith("fourier"):
        F, packet = qm.conventions.fourier(p["name"], p["sign"], p["hbar"]), qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"])
        k = F.to_core([p["q"]], [0])["k"]
        out = F.from_core(k, packet.phi(k))
        assert abs(out["q"][0] - p["q"]) < 1e-15
        return out["phi"][0]
    kind, name = name.split(".")
    well = getattr(qm.conventions, f"{kind}_well")(**_mp(p, "V0", "size", "layout", "zero", "m", "hbar"))
    return getattr(well, name)(*[p[k] for k in ("n", "i", "j", "x") if k in p])


def evaluate(qm, func, p):
    module = func.split(".")[0]
    if module in ("uncertainty", "conventions") or func == "units.convert":
        v = _around(qm, func.removesuffix("_re").removesuffix("_im"), p)
        return np.imag(v) if func.endswith("_im") else np.real(v)
    if module in ("condensate1d", "coupled1d", "levels", "hubbard"):
        v = _several(qm, func.removesuffix("_re").removesuffix("_im"), p)
        return np.imag(v) if func.endswith("_im") else np.real(v)
    if module in ("matrix", "density", "lindblad", "fock", "cavity"):
        v = _small(qm, func.removesuffix("_re").removesuffix("_im"), p)
        return np.imag(v) if func.endswith("_im") else np.real(v)
    if module == "perturb":
        v = _perturbed(qm, func[8:].removesuffix("_re").removesuffix("_im"), p)
        return np.imag(v) if func.endswith("_im") else np.real(v)
    if func in ("condensate.slab_mode", "feedback.filtered_moments"):
        f = qm.condensate.slab_mode if module == "condensate" else qm.feedback.filtered_moments
        return f(**{k: v for k, v in p.items() if k != "of"})[p["of"]]
    if module == "feedback":
        return _watched(qm, func[9:], p)
    if module == "cooling":
        return _cooled(qm, func[8:], p)
    if module == "fluid":
        v = _fluid(qm, func[6:].removesuffix("_re").removesuffix("_im"), p)
        return np.imag(v) if func.endswith("_im") else np.real(v)
    if module == "field":
        v = _field(qm, func[6:].removesuffix("_re").removesuffix("_im"), p)
        return np.imag(v) if func.endswith("_im") else np.real(v)
    mh = _mp(p, "m", "hbar")
    if func.startswith("units."):
        _, system, field = func.split(".")
        return getattr(getattr(qm.units, system), field)
    match func:
        case "infinite.energy":
            return qm.wells.infinite(p["L"], **mh).energy(p["n"])
        case "infinite.sigma_x":
            return qm.wells.infinite(p["L"], **mh).sigma_x(p["n"])
        case "infinite.sigma_p":
            return qm.wells.infinite(p["L"], **mh).sigma_p(p["n"])
        case "infinite.x_matrix":
            return qm.wells.infinite(p["L"], **mh).x_matrix(p["i"], p["j"])
        case "infinite.psi":
            return qm.wells.infinite(p["L"], **mh).psi(p["n"], p["x"])
        case "infinite.uncertainty":
            w = qm.wells.infinite(p["L"], **mh)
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
            return qm.superpose(qm.wells.harmonic(p["omega"], **mh), p["coeffs"]).mean_x(p["t"])
        case "finite.count":
            return qm.wells.finite(p["V0"], p["a"], **mh).count
        case "finite.energy":
            return qm.wells.finite(p["V0"], p["a"], **mh).bound_states()[p["n"] - 1]["E"]
        case "finite.psi":
            return qm.wells.finite(p["V0"], p["a"], **mh).psi(p["n"], p["x"])
        case "barrier.T":
            return qm.scatter.barrier(p["V0"], p["a"], **mh).T(p["E"])
        case "barrier.T_wide":
            return qm.scatter.barrier(p["V0"], p["a"], **mh).T_wide(p["E"])
        case "well.T":
            return qm.scatter.well(p["V0"], p["a"], **mh).T(p["E"])
        case "step.T":
            return qm.scatter.step(p["V0"], **mh).T(p["E"])
        case "piecewise.T":
            return qm.scatter.piecewise(p["edges"], p["V"], **mh).solve(p["E"]).T
        case "gaussian.sigma":
            return qm.packets.free_gaussian(p["sigma0"], **mh).sigma(p["t"])
        case "gaussian.mean_x":
            return qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"], **mh).mean_x(p["t"])
        case "gaussian.psi_re" | "gaussian.psi_im":
            g = qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"], **mh)
            v = g.psi(p["x"], p["t"])
            return v.real if func.endswith("re") else v.imag
        case "gaussian.phi_re" | "gaussian.phi_im":
            v = qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"], **mh).phi(p["k"], p.get("t", 0.0))
            return v.real if func.endswith("re") else v.imag
        case "box.phi":
            return qm.fourier.box(p["a"]).phi(p["k"])
        case "box.series_coeff":
            return qm.fourier.box(p["a"]).series_coeff(p["n"], p["L"])
        case "superpose.mean_energy":
            return qm.superpose(qm.wells.infinite(p["L"], **mh), p["coeffs"]).mean_energy
        case "superpose.delta_energy":
            return qm.superpose(qm.wells.infinite(p["L"], **mh), p["coeffs"]).delta_energy
        case "superpose.mean_x":
            return qm.superpose(qm.wells.infinite(p["L"], **mh), p["coeffs"]).mean_x(p["t"])
        case "superpose.beat_period":
            return qm.superpose(qm.wells.infinite(p["L"], **mh), p["coeffs"]).beat_period(p["i"], p["j"])
        case "superpose.psi_map_re" | "superpose.psi_map_im":
            v = qm.superpose(qm.wells.infinite(p["L"], **mh), p["coeffs"]).psi_map(p["x"], p["t"])[tuple(p["at"])]
            return v.real if func.endswith("re") else v.imag
        case "solve1d.eigen" | "solve1d.shoot":
            g = qm.Grid.dirichlet(len(p["V"]), p["x_min"], p["x_max"])
            if func.endswith("shoot"):
                return qm.solve1d.shoot(p["V"], g, p["E"], **mh)["mismatch"]
            return qm.solve1d.eigen(p["V"], g, count=p["level"] + 1, **mh)["energies"][p["level"]]
        case "solve2d.eigen":
            V, region = np.array(p["V"]), np.array(p["region"]) if "region" in p else None
            g = qm.Grid2D.periodic(V.shape, p["length"])
            return qm.solve2d.eigen(V, g, region, count=p["level"] + 1, **mh)["energies"][p["level"]]
        case "evolve1d.step_re" | "evolve1d.step_im":
            g = qm.Grid.periodic(len(p["V"]), p["length"])
            v = qm.evolve1d.split_step(g, np.array(p["V"]), p["dt"], **mh, **_mp(p, "g")).step(np.array(p["start"]), p["steps"])[p["at"]]
            return v.real if func.endswith("re") else v.imag
        case "evolve2d.step_re" | "evolve2d.step_im":
            V, start, A = np.array(p["V"]), np.array(p["start"]), [np.array(a) for a in p["A"]] if "A" in p else None
            g = qm.Grid2D.periodic(V.shape, p["length"])
            v = qm.evolve2d.split_step(g, V, p["dt"], A=A, **mh, **_mp(p, "g")).step(start, p["steps"])[tuple(p["at"])]
            return v.real if func.endswith("re") else v.imag
        case "evolve2d.flux_tube":
            g = qm.Grid2D.periodic(p["n"], p["length"])
            return qm.evolve2d.flux_tube(g, p["flux"], p["radius"], p["center"], p["hbar"])["xy".index(p["axis"])][tuple(p["at"])]
        case "phase_space.wigner":
            g = qm.Grid.periodic(p["n"], p["length"])
            psi = qm.packets.free_gaussian(p["sigma0"], p["x0"], p["k0"]).psi(g.x)
            return qm.phase_space.wigner(psi, g, [p["p"]], p["hbar"])[p["at"], 0]
        case "cat.wigner" | "cat.density" | "cat.mean_n" | "cat.purity":
            c = qm.phase_space.cat(complex(*p["alpha"]), p["phase"], p["kappa"], p["omega"], p["m"], p["hbar"])
            if func == "cat.wigner":
                return c.wigner([p["x"]], [p["p"]], p["t"])[0, 0]
            return c.density(p["x"], p["t"]) if func == "cat.density" else getattr(c, func[4:])(p["t"])
        case "hydrogen.energy" | "hydrogen.mean_r" | "hydrogen.radial":
            h = qm.hydrogen(p["Z"], p["m"], p["k"], p["hbar"])
            return getattr(h, func[9:])(*(p[key] for key in ("n", "l", "r") if key in p))
        case "hydrogen.polar":
            return qm.hydrogen().polar(p["l"], p["m"], p["u"])
        case "hydrogen.x_matrix" | "hydrogen.z_matrix":
            v = qm.hydrogen(**_mp(p, "Z", "m", "k", "hbar")).position_matrix(p["s1"], p["s2"])["xyz".index(func[9])]
            assert v.imag == 0
            return v.real
        case "qubit.rabi":
            return qm.qubit.rabi(p["omega"], p["delta"], p["t"])
        case "qubit.ramsey":
            return qm.qubit.ramsey(p["omega"], p["delta"], p["wait"])
        case "qubit.rotate":
            return qm.qubit.rotate(p["v"], p["omega"], p["delta"], p["phase"], p["t"])["xyz".index(p["axis"])]
        case "bell.pp":
            return qm.bell.probabilities(p["a"], p["b"], p["visibility"])["pp"]
        case "bell.local_correlation":
            return qm.bell.local_correlation(p["a"], p["b"])
        case "eraser.plus" | "eraser.minus":
            s = qm.eraser.slits(p["separation"], p["width"], p["wavelength"], p["distance"])
            return s.joint(p["x"], p["theta"], p["phase"], p["coherence"])[func[7:]]
        case "ghost.joint":
            return getattr(qm.ghost, p["kind"])(p["delta"], p["spread"]).joint(p["plane"], p["first"], p["second"])
        case "ghost.image":
            return getattr(qm.ghost, p["kind"])(p["delta"], p["spread"]).image(p["plane"], p["rects"], p["x"], p["y"])[0, 0]
        case "paths.kernel_re" | "paths.kernel_im":
            v = qm.paths.free(p["t"], p["m"], p["hbar"]).kernel(p["a"], p["b"])
            return v.real if func.endswith("re") else v.imag
        case "paths.opening_re" | "paths.opening_im":
            v = qm.paths.kinked(p["t1"], p["t2"], p["m"], p["hbar"]).opening(p["a"], p["b"], p["y0"], p["y1"])
            return v.real if func.endswith("re") else v.imag
        case "paths.mean_arrow_re" | "paths.mean_arrow_im":
            v = qm.paths.mean_arrow(p["kinks"], p["spread"])
            return v.real if func.endswith("re") else v.imag
        case "hom.coincidence":
            v = qm.hom.overlap(p["delay"], p["sigma"], p["detuning"], p["angle"])
            return qm.hom.probabilities(v, p["reflectivity"], p["statistics"])["coincidence"]
        case "hom.overlap":
            return qm.hom.overlap(p["delay"], p["sigma"], p["detuning"], purity=p["purity"])
        case "hom.classical":
            return qm.hom.classical(p["overlap"], p["reflectivity"])
        case "frames.change" | "frames.purity":
            v = qm.frames.change(np.array(p["re"]) + 1j * np.array(p["im"]))
            return qm.frames.purity(v) if func.endswith("purity") else v[tuple(p["at"])].real
        case "lattice.energy" | "lattice.velocity":
            return getattr(qm.lattice.optical(p["depth"], p["d"], p["m"], p["hbar"]), func[8:])(p["k"], p["band"])
        case "lattice.width" | "lattice.gap":
            return getattr(qm.lattice.optical(p["depth"], p["d"], p["m"], p["hbar"]), func[8:])
        case "lattice.bloch_period" | "lattice.swing" | "lattice.zener":
            return getattr(qm.lattice.optical(p["depth"], p["d"], p["m"], p["hbar"]), func[8:])(p["force"])
        case "grover.success" | "grover.marked_re" | "grover.marked_im" | "grover.rest_re" | "grover.rest_im":
            s = qm.grover.search(p["items"], p["marked"])
            if func == "grover.success":
                return s.success(p["steps"])
            v = s.amplitudes(p["steps"])[func[7:-3]]
            return v.real if func.endswith("re") else v.imag
        case "grover.classical":
            return qm.grover.search(p["items"], p["marked"]).classical(p["looks"])
        case "shor.probability":
            return qm.shor.register(p["period"], p["qubits"]).probability(p["reading"])
        case "shor.amplitude_re" | "shor.amplitude_im":
            v = qm.shor.register(p["period"], p["qubits"]).amplitude(p["reading"], p["offset"], p["teeth"])
            return v.real if func.endswith("re") else v.imag
        case "shor.chance":
            return qm.shor.chance(p["base"], p["modulus"], p["qubits"])
        case "ions.both0" | "ions.both1" | "ions.odd" | "ions.fidelity":
            g = qm.ions.gate(p["coupling"], p["detuning"], p["nbar"])
            return g.fidelity(p["t"]) if func == "ions.fidelity" else g.populations(p["t"])[func[5:]]
        case "ions.displacement_re" | "ions.displacement_im":
            v = qm.ions.gate(p["coupling"], p["detuning"]).displacement(p["t"])
            return v.real if func.endswith("re") else v.imag
        case "ions.phase":
            return qm.ions.gate(p["coupling"], p["detuning"]).phase(p["t"])
        case "zeno.driven" | "zeno.population":
            return getattr(qm.zeno, func[5:])(p["n"], p["angle"])
        case "zeno.watched":
            return qm.zeno.decay(p["rate"], p["width"], p["detuning"]).watched(p["t"], p["n"])
        case "zeno.amplitude_re" | "zeno.amplitude_im":
            v = qm.zeno.decay(p["rate"], p["width"], p["detuning"]).amplitude(p["t"])
            return v.real if func.endswith("re") else v.imag
        case "hbt.filling":
            return qm.hbt.filling(p["density"], qm.hbt.length(p["size"], p["t"], p["m"], p["hbar"]), p["axes"])
        case "hbt.g2":
            return qm.hbt.g2(p["distance"], qm.hbt.length(p["size"], p["t"], p["m"], p["hbar"]), p["statistics"], p["blur"], p["axes"])
        case "spin.rotation":
            return qm.spin.rotation(p["j"], p["angle"])[tuple(p["at"])]
        case "spin.kernel":
            return qm.spin.kernel(p["j"], p.get("s", 0))[p["at"]]
        case "spin.matrices_re" | "spin.matrices_im":
            v = qm.spin.matrices(p["j"])[p["axis"]][tuple(p["at"])]
            return np.real(v) if func.endswith("re") else np.imag(v)
        case "teleport.arrow":
            return qm.teleport.arrows(p["v"], p["quality"])[p["answer"], "xyz".index(p["axis"])]
        case "teleport.swap":
            return qm.teleport.swap(p["first"], p["second"])[p["answer"], "xyz".index(p["axis"])]
        case "teleport.intact":
            return qm.teleport.intact(p["quality"], p["qubits"])
        case "teleport.register":
            z = qm.teleport.register(np.array(p["re"]) + 1j * np.array(p["im"]), p["answers"])
            z = z[p["at"][0]] * np.conj(z[p["at"][1]])
            return z.real if p["part"] == "re" else z.imag
        case "bragg.share" | "bragg.turn":
            out = qm.bragg.pulse(p["order"], p["rabi"], p["width"], p["shape"], step=0.005, **{k: p[k] for k in ("zeros", "tones") if k in p}).amplitudes(p["offset"])
            at = dict(zip(out["orders"].tolist(), out["psi"]))
            return abs(at[p["m"]]) ** 2 if func == "bragg.share" else float(np.angle(at[p["order"]] / at[-p["order"]]))
        case "condensate.polylog":
            return qm.condensate.polylog(p["order"], p["z"])
        case "fermi.integral":
            return qm.fermi.integral(p["order"], p["u"])
    if func.startswith(("spin.evolve_", "spin.moments.", "spin.squeezing.")):
        state = qm.spin.evolve(qm.spin.rotation(p["n"] / 2, math.pi / 2)[:, 0], p["t"], p["field"], p["twist"])
        if func.startswith("spin.evolve_"):
            return state[p["at"]].real if func.endswith("re") else state[p["at"]].imag
        if func.startswith("spin.moments."):
            return qm.spin.moments(state)[func[13:]][tuple(p["at"])]
        return qm.spin.squeezing(state)[func[15:]]
    if func.startswith("spin.twist."):
        return qm.spin.twist(p["n"], p["angle"])[func[11:]]
    if func.startswith("fermi."):
        trap = qm.fermi.trap(p["atoms"], p["axial"], p["radial"], p["m"], p["hbar"])
        match func[6:]:
            case "column":
                return trap.column(p["x"], p["y"], p["t"])[0, 0]
            case "occupation":
                return trap.occupation(p["E"], p["t"])
            case "cloud":
                return trap.cloud(p["t"], p["flight"])[0]
            case name:
                return getattr(trap, name)(p["t"])
    if func.startswith("condensate."):
        trap = qm.condensate.trap(p["atoms"], p["axial"], p["radial"], p["a"], p["m"], p["hbar"])
        if func.endswith("scales"):
            return trap.scales(p["flight"])[("axial", "radial").index(p["along"])]
        return trap.fraction(p["t"]) if func.endswith("fraction") else trap.column(p["x"], p["y"], p["t"])[func[11:]][0, 0]
    raise KeyError(func)


@pytest.mark.parametrize("row", ROWS, ids=[r["id"] for r in ROWS])
def test_oracle(qm, row):
    got = float(evaluate(qm, row["func"], json.loads(row["params"])))
    want = float(row["expected"])
    tol = float(row["atol"]) + float(row["rtol"]) * abs(want)
    assert abs(got - want) <= tol, f"got {got!r}, want {want!r} (diff {got - want:.3e}, tol {tol:.1e})"


def test_every_function_is_covered():
    assert {r["func"].split(".")[0] for r in ROWS} >= {"infinite", "finite", "barrier", "well", "step", "piecewise",
                                                        "gaussian", "box", "superpose", "units", "cat",
                                                        "hydrogen", "qubit", "bell", "eraser", "ghost", "paths",
                                                        "hom", "frames", "lattice", "grover", "shor", "ions", "zeno", "hbt", "spin", "condensate", "fermi", "teleport", "bragg",
                                                        "solve1d", "solve2d", "evolve1d", "evolve2d", "phase_space",
                                                        "matrix", "density", "lindblad", "feedback", "field", "fluid", "fock", "cavity", "cooling", "condensate1d", "coupled1d", "levels", "hubbard"}
    assert not math.isnan(len(ROWS))
