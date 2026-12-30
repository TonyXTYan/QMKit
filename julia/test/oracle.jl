# Every row of oracle/oracle.csv, which all the implementations have to reproduce.

import JSON
import QMKit as qm

"The modules that the reference table covers and this package leaves out, on purpose."
const LEFT_OUT = String[]

"The keyword arguments among a row's parameters."
pick(p, names...) = (; (n => p[String(n)] for n in names if haskey(p, String(n)))...)
masses(p) = pick(p, :m, :hbar)
grid_of(p) = pick(p, :separation, :width, :wavelength, :distance)
part(func, z) = endswith(func, "_re") ? real(z) : imag(z)
index(p) = CartesianIndex((p["at"] .+ 1)...)

"A matrix, and a state, of the rows on small systems."
table(m) = permutedims(reduce(hcat, [complex.(Float64.(a), Float64.(b)) for (a, b) in zip(m["re"], m["im"])]))
state(rows) = [complex(z...) for z in rows]
function small(family, name, p)
    at() = p["at"] isa Vector ? index(p) : p["at"] + 1
    if family == "matrix"
        name == "evolve" && return qm.Matrix.evolve(table(p["H"]), state(p["psi"]), p["t"]; hbar = p["hbar"])[at()]
        values, vectors = qm.Matrix.eigh(table(p["H"]))
        return name == "eigh.value" ? values[p["level"]+1] : vectors[p["at"]+1, p["level"]+1]
    elseif family == "density"
        name == "reduce" && return qm.Density.reduce(state(p["psi"]), Int.(p["dims"]), p["keep"] .+ 1)[at()]
        name == "concurrence" && return qm.Density.concurrence(state(p["psi"]))
        return name == "purity" ? qm.Density.purity(table(p["rho"])) : qm.Density.entropy(table(p["rho"]); base = p["base"])
    elseif family == "lindblad"
        H, jumps = table(p["H"]), table.(p["jumps"])
        name == "evolve" && return qm.Lindblad.evolve(H, jumps, table(p["rho"]), [p["t"]]; hbar = p["hbar"])[1][at()]
        name == "steady" && return qm.Lindblad.steady(H, jumps; hbar = p["hbar"])[at()]
        if startswith(name, "monitor")
            watch = qm.Lindblad.monitor(H, jumps, p["dt"]; efficiency = p["efficiency"], drives = table.(p["drives"]), hbar = p["hbar"])
            out = qm.step(watch, haskey(p, "psi") ? state(p["psi"]) : table(p["rho"]), p["noise"], p["drive"])
            name == "monitor.record" && return out.record[p["at"]+1]
            return (haskey(p, "psi") ? out.state * out.state' : out.state)[at()]
        end
        draws = Iterators.Stateful(Iterators.flatten((p["draws"], Iterators.repeated(0.0))))
        click = qm.Lindblad.trajectory(H, jumps, state(p["psi"]), [8.0], () -> popfirst!(draws)).clicks[p["click"]+1]
        return name == "click.t" ? click.t : click.jump - 1
    elseif family == "fock"
        startswith(name, "beat_weight.") && return getproperty(qm.Fock.beat_weight(p["mean_a"], p["mean_b"], p["joint"]), Symbol(name[13:end]))
        name == "poisson" && return qm.Fock.poisson(p["mean"], p["n"])
        beam = startswith(name, "beam")
        out = beam ? qm.Fock.beam_splitter(state(p["psi"]), p["sizes"]; pick(p, :theta, :phase)...) : qm.Fock.coherent(complex(p["alpha"]...), p["size"])
        return endswith(name, "lost") ? out.lost : out.psi[beam ? p["at"][1] * p["sizes"][2] + p["at"][2] + 1 : at()]
    end
    atom = qm.Cavity.jaynes_cummings(; pick(p, :g, :delta, :hbar)...)
    return name == "level" ? qm.levels(atom, p["n"])[p["upper"]+1] : qm.excited(atom, qm.Fock.coherent(p["alpha"], p["size"]).psi, p["t"])
end

"Of atoms in six beams of light."
function cooled(name, p)
    startswith(name, "coldest") && return getproperty(qm.Cooling.coldest(; pick(p, :saturation, :gamma, :hbar)...), Symbol(name[9:end]))
    trap = qm.Cooling.trap(; pick(p, :detuning, :saturation, :gradient, :waist, :moment, :gamma, :k, :hbar)...)
    name == "rates" && return qm.rates(trap, p["position"], p["velocity"])[p["beam"]+1]
    name == "force" && return qm.force(trap, p["position"], p["velocity"])[p["axis"]+1]
    return getproperty(trap, Symbol(name))
end

"Of a flat quantum fluid."
function fluid(name, p)
    startswith(name, "vortex_pair.") && return getproperty(qm.Fluid.vortex_pair(; pick(p, :x1, :y1, :x2, :y2, :circulation, :t)...), Symbol(name[13:end]))
    startswith(name, "damped_mode.") && return getproperty(qm.Fluid.damped_mode(; pick(p, :omega, :rate, :q, :p, :dt, :steps)...), Symbol(name[13:end]))
    startswith(name, "flat") && return getproperty(qm.Fluid.flat(; pick(p, :a, :omega, :m, :hbar)...), Symbol(name[6:end]))
    name == "box" && return qm.Fluid.box(qm.Grid2D(n = p["n"], length = p["length"]), p["side"], p["height"]; edge = p["edge"])[index(p)]
    if startswith(name, "worldlines.")
        lines = qm.Fluid.worldlines(p["phases"], p["shape"]; periodic = p["periodic"])
        name == "worldlines.points" && return sum(length, lines.paths; init = 0)
        name == "worldlines.dt" && return sum(path -> last(path)[3] - first(path)[3], lines.paths; init = 0.0)
        return length(getproperty(lines, Symbol(chopprefix(name, "worldlines."))))
    end
    if startswith(name, "next_gap.")
        step = qm.Fluid.next_gap(p["short"], p["long"], p["prefer_long"])
        return getproperty(step, Symbol(chopprefix(name, "next_gap.")))
    end
    if startswith(name, "link.") || startswith(name, "nearest.")
        vortices(key) = [(x = v["x"], y = v["y"], sign = v["sign"]) for v in p[key]]
        rule, field = split(name, '.')
        match_pair = rule == "link" ? qm.Fluid.link : qm.Fluid.nearest
        links = match_pair(vortices("before"), vortices("after"), p["reach"]; period = p["period"]).links
        return field == "count" ? length(links) : getproperty(first(links), Symbol(field))
    end
    plane(key) = haskey(p, key) ? permutedims(reduce(hcat, Vector{Float64}.(p[key]))) : nothing
    psi = haskey(p, "psi") ? table(p["psi"]) : zeros(8, 4)
    gas = qm.Fluid.gas(qm.Grid2D(n = size(psi), length = Tuple(p["length"])); pick(p, :g, :density, :m, :hbar)...)
    V = plane("V")
    startswith(name, "spectra_at") && return getproperty(qm.spectra_at(gas, psi, p["k"]; inside = plane("inside")), Symbol(name[12:end]))[1]
    startswith(name, "spectra") && return getproperty(qm.spectra(gas, psi; inside = plane("inside")), Symbol(name[9:end]))[p["ring"]+1]
    startswith(name, "flux") && return getproperty(qm.flux(gas, psi, [p["scale"]]; V, loop = plane("loop")), Symbol(name[6:end]))[1]
    if startswith(name, "vortices")
        found = qm.vortices(gas, psi)
        return name == "vortices.count" ? length(found) : getproperty(found[p["at"]+1], Symbol(name[10:end]))
    end
    name == "frequency" && return qm.frequency(gas, p["k"])
    startswith(name, "bogoliubov.") && return getproperty(qm.bogoliubov(gas, p["k"]), Symbol(name[12:end]))
    name == "fastest_fading" && return qm.fastest_fading(gas, p["k"], p["time"])
    name == "energy" && return qm.energy(gas, psi; V)
    startswith(name, "motion.") && return getproperty(qm.motion(gas, psi), Symbol(name[8:end]))
    name in ("settle_re", "settle_im") && return part(name, qm.settle(gas, psi, V, p["time"])[index(p)])
    name in ("imprint_re", "imprint_im") &&
        return part(name, qm.imprint(gas, psi, [(x = v["x"], y = v["y"], sign = v["sign"]) for v in p["vortices"]], p["side"])[index(p)])
    if name == "loop"
        watch = qm.Fluid.loop(gas, k -> p["rate"] * exp(-k^2), p["time"]; most = p["most"])
        @assert iszero(qm.look(watch, abs2.(psi)))
        return qm.look(watch, abs2.(psi) .+ plane("change"))[index(p)]
    end
    return getproperty(gas, Symbol(name))
end

"Of an oscillator that is watched and steered."
function watched(name, p)
    atom = qm.Feedback.oscillator(; pick(p, :strength, :efficiency, :heating, :omega, :m, :hbar)...)
    if startswith(name, "step")
        out = qm.step(qm.stepper(atom, p["dt"]), NamedTuple{(:x, :p, :xx, :pp, :xp)}(Tuple(Float64.(p["state"]))), p["noise"]; force = p["force"])
        return name == "step.record" ? out.record : getproperty(out.state, Symbol(p["of"]))
    end
    v = startswith(name, "control") ? getproperty(qm.control(atom, p["gain"]; stiffness = p["stiffness"]), Symbol(chopprefix(name, "control."))) :
        getproperty(atom, Symbol(name))
    return haskey(p, "of") ? getproperty(v, Symbol(p["of"])) : v
end

"Of a free field."
function free_field(name, p)
    f = qm.Field.scalar(p["mass"]; c = p["c"], hbar = p["hbar"])
    what, part = startswith(name, "particle.psi") ? ("particle", "psi") : contains(name, ".") ? split(name, ".") : (name, "")
    what == "gap" && return f.gap
    does = getproperty(qm, Symbol(what))
    haskey(p, "k") && return does(f, p["k"])
    given = Any[Float64.(p[key]) for key in ("phi", "pi", "normals") if haskey(p, key)]
    haskey(p, "psi") && push!(given, [complex(Float64(re), Float64(im)) for (re, im) in p["psi"]])
    out = does(f, given..., qm.PeriodicGrid(n = p["n"], length = p["length"], center = p["center"]), (p[key] for key in ("t",) if haskey(p, key))...)
    haskey(p, "at") || return out
    return (part == "" ? out : getproperty(out, Symbol(part)))[p["at"]+1]
end

"Of condensates on a line, coupled levels and bosons on sites, likewise."
function several(family, name, p)
    if family == "condensate1d"
        out = getproperty(qm.Solve1D.condensate(Float64.(p["V"]), qm.PeriodicGrid(n = Base.length(p["V"]), length = p["length"]), p["g"]; masses(p)...), Symbol(name))
        return name == "psi" ? out[p["at"]+1] : out
    elseif family == "coupled1d"
        entry(e) = e isa AbstractVector ? Float64.(e) : e
        grid = qm.PeriodicGrid(n = Base.length(p["start"][1]), length = p["length"])
        steps = qm.Evolve1D.coupled(grid, [entry.(row) for row in p["V"]], p["dt"]; g = p["g"], masses(p)...)
        return qm.step(steps, [complex(Float64.(s)) for s in p["start"]], p["steps"])[p["level"]+1][p["at"]+1]
    elseif family == "levels"
        terms = table.(p["terms"])
        H(x) = sum(T * x^(k - 1) for (k, T) in enumerate(terms))
        name == "evolve" && return qm.Levels.evolve(H, state(p["psi"]), [p["t"]]; hbar = p["hbar"])[1][p["at"]+1]
        out = qm.Levels.follow(H, Float64.(p["values"]))
        return endswith(name, "value") ? out.values[p["place"]+1][p["line"]+1] : out.vectors[p["place"]+1][p["at"]+1, p["line"]+1]
    end
    name == "lobe" && return qm.Hubbard.lobe(p["mu"]; filling = p["filling"])
    chain = qm.Hubbard.chain(; pick(p, :atoms, :sites, :J, :U, :ring, :hbar)...)
    if name in ("evolve", "numbers")
        psi = qm.evolve(chain, [i == 1 ? 1.0 : 0.0 for i in eachindex(chain.states)], p["t"])
        return name == "evolve" ? psi[p["at"]+1] : qm.numbers(chain, psi)[p["site"]+1]
    end
    energy, psi = qm.ground(chain)
    name == "energy" && return energy
    name == "ground" && return psi[p["at"]+1]
    name == "variance" && return qm.variance(chain, psi)[p["site"]+1]
    return name == "coherence" ? qm.coherence(chain, psi)[index(p)] : qm.momentum(chain, psi, p["k"])
end

"Of perturbation theory. Levels count from 1 here."
function perturbed(name, p)
    H0, V, level = table(p["H0"]), table(p["V"]), p["level"] + 1
    if startswith(name, "mixing")
        out = qm.Perturb.mixing(H0, V, level)
        return name == "mixing.part" ? out.parts[p["at"]+1] : abs2(out.amplitudes[p["at"]+1])
    end
    series = qm.Perturb.expand(H0, V, level; order = p["order"], within = get(p, "within", 0))
    startswith(name, "radius") && return getproperty(qm.Perturb.radius(series.energies), Symbol(name[8:end]))
    if startswith(name, "at.")
        out = qm.at(series, p["strength"]; order = p["upto"])
        return name == "at.value" ? out.values[p["line"]+1] : abs2(out.vectors[p["row"]+1, p["line"]+1])
    end
    name == "expand.energy" && return series.energies[p["k"]+1]
    return getproperty(series, Symbol(name[8:end]))[p["k"]+1][(p["at"] .+ 1)...]
end

"Of what goes around a formula: units, errors and conventions."
function around(family, name, p)
    known(x) = x isa AbstractString && x in ("SI", "EV_NM_FS", "ATOMIC", "LAB_ATOM") ? getproperty(qm.Units, Symbol(x)) : x
    system(x) = known(x)
    function system(x::AbstractVector)
        x[1] == "relativistic" && return qm.Units.relativistic(x[2])
        return x[1] == "recoil" ? qm.Units.recoil(m = x[2], k = x[3], base = known(x[4])) : qm.Units.scaled(m = x[2], length = x[3], base = known(x[4]))
    end
    name == "convert" && return getproperty(qm, family == "units" ? :Units : :Conventions).convert(p["value"], p["quantity"], system(p["from"]), system(p["to"]))
    if family == "uncertainty"
        f = Dict("well" => (L, m) -> qm.energy(qm.Wells.infinite(; L, m), 1), "tunnel" => (V0, a) -> qm.T(qm.Scatter.barrier(; V0, a), 1), "sum" => (x, y) -> x + 2y, "product" => *, "cubic" => (x, y) -> x^3 + y^2)[p["f"]]
        c = p["correlation"]
        errors = iszero(c) ? Float64.(p["errors"]) : qm.Uncertainty.covariance(Float64.(p["errors"]), [1 c; c 1])
        draws = Iterators.Stateful(get(p, "draws", []))
        got = getproperty(qm.Uncertainty.propagate(f, Float64.(p["values"]), errors; random = () -> popfirst!(draws), pick(p, :method, :samples)...), Symbol(name))
        return haskey(p, "at") ? got[p["at"]+1] : got
    elseif name == "fourier"
        F = qm.Conventions.fourier(; pick(p, :name, :sign, :hbar)...)
        k = qm.to_core(F, p["q"], 0).k
        q, phi = qm.from_core(F, k, qm.phi(qm.Packets.free_gaussian(; pick(p, :sigma0, :x0, :k0)...), k))
        @test abs(q - p["q"]) < 1e-15
        return phi
    end
    kind, name = split(name, ".")
    well = getproperty(qm.Conventions, Symbol(kind, "_well"))(; pick(p, :V0, :size, :layout, :zero, :m, :hbar)...)
    return getproperty(qm, Symbol(name))(well, (p[key] for key in ("n", "i", "j", "x") if haskey(p, key))...)
end

function evaluate(func, p)
    family, name = split(func, "."; limit = 2)
    if family in ("uncertainty", "conventions") || func == "units.convert"
        return endswith(func, "_im") ? imag(around(family, chopsuffix(name, "_im"), p)) : real(around(family, chopsuffix(name, "_re"), p))
    end
    if family in ("condensate1d", "coupled1d", "levels", "hubbard")
        return endswith(func, "_im") ? imag(several(family, chopsuffix(name, "_im"), p)) : real(several(family, chopsuffix(name, "_re"), p))
    end
    if family in ("matrix", "density", "lindblad", "fock", "cavity")
        return endswith(func, "_im") ? imag(small(family, chopsuffix(name, "_im"), p)) : real(small(family, chopsuffix(name, "_re"), p))
    end
    if family == "perturb"
        return endswith(func, "_im") ? imag(perturbed(chopsuffix(name, "_im"), p)) : real(perturbed(chopsuffix(name, "_re"), p))
    end
    if func == "condensate.slab_mode"
        mode = qm.Condensate.slab_mode(; pick(p, :height, :coupling, :density, :k, :profile)..., masses(p)...)
        return getproperty(mode, Symbol(p["of"]))
    elseif func == "feedback.filtered_moments"
        moments = qm.Feedback.filtered_moments(; pick(p, :omega, :gain, :bandwidth, :noise, :m)...)
        return getproperty(moments, Symbol(p["of"]))
    end
    family == "feedback" && return watched(name, p)
    family == "cooling" && return cooled(name, p)
    family == "fluid" && return fluid(name, p)
    family == "field" && return endswith(name, "_im") ? imag(free_field(name, p)) : real(free_field(name, p))
    if family == "units"
        system, field = split(name, ".")
        return getproperty(getproperty(qm.Units, Symbol(system)), Symbol(field))
    elseif family in ("infinite", "finite", "harmonic")
        w = getproperty(qm.Wells, Symbol(family))(; pick(p, :L, :V0, :a, :omega)..., masses(p)...)
        name == "count" && return w.count
        name == "uncertainty" && return qm.sigma_x(w, p["n"]) * qm.sigma_p(w, p["n"])
        return getproperty(qm, Symbol(name))(w, (p[key] for key in ("n", "i", "j", "x") if haskey(p, key))...)
    elseif family in ("barrier", "well", "step")
        return getproperty(qm, Symbol(name))(getproperty(qm.Scatter, Symbol(family))(; pick(p, :V0, :a)..., masses(p)...), p["E"])
    elseif family == "piecewise"
        return qm.solve(qm.Scatter.piecewise(; edges = p["edges"], V = p["V"], masses(p)...), p["E"]).T
    elseif family == "gaussian"
        g = qm.Packets.free_gaussian(; pick(p, :sigma0, :x0, :k0)..., masses(p)...)
        name in ("sigma", "mean_x") && return getproperty(qm, Symbol(name))(g, p["t"])
        return part(func, startswith(name, "psi") ? qm.psi(g, p["x"], p["t"]) : qm.phi(g, p["k"], get(p, "t", 0)))
    elseif family == "box"
        b = qm.Fourier.box(a = p["a"])
        return name == "phi" ? qm.phi(b, p["k"]) : qm.series_coeff(b, p["n"], p["L"])
    elseif startswith(family, "superpose")
        basis = haskey(p, "L") ? qm.Wells.infinite(; L = p["L"], masses(p)...) : qm.Wells.harmonic(; omega = p["omega"], masses(p)...)
        s = qm.superpose(basis, Float64.(p["coeffs"]))
        startswith(name, "psi_map") && return part(func, qm.psi_map(s, Float64.(p["x"]), Float64.(p["t"]))[index(p)])
        name == "beat_period" && return qm.beat_period(s, p["i"], p["j"])
        return name == "mean_x" ? qm.mean_x(s, p["t"]) : getproperty(s, Symbol(name))
    elseif family == "solve1d"
        g = qm.DirichletGrid(n = Base.length(p["V"]), x_min = p["x_min"], x_max = p["x_max"])
        V = Float64.(p["V"])
        name == "shoot" && return qm.Solve1D.shoot(V, g, p["E"]; masses(p)...).mismatch
        return qm.Solve1D.eigen(V, g; count = p["level"] + 1, masses(p)...).energies[p["level"]+1]
    elseif family == "solve2d"
        plane(x) = permutedims(reduce(hcat, Vector{Float64}.(x)))
        V, region = plane(p["V"]), haskey(p, "region") ? plane(p["region"]) : nothing
        return qm.Solve2D.eigen(V, qm.Grid2D(n = size(V), length = Tuple(p["length"])), region; count = p["level"] + 1, masses(p)...).energies[p["level"]+1]
    elseif func == "evolve2d.flux_tube"
        g = qm.Grid2D(n = p["n"], length = Tuple(p["length"]))
        return qm.Evolve2D.flux_tube(g, p["flux"], p["radius"]; hbar = p["hbar"], center = Tuple(p["center"]))[findfirst(p["axis"], "xy")[1]][index(p)]
    elseif family in ("evolve1d", "evolve2d")
        array(x) = x[1] isa AbstractVector ? permutedims(reduce(hcat, Vector{Float64}.(x))) : Float64.(x)
        V, start = array(p["V"]), array(p["start"])
        g = V isa Vector ? qm.PeriodicGrid(n = Base.length(V), length = p["length"]) : qm.Grid2D(n = size(V), length = Tuple(p["length"]))
        A = haskey(p, "A") ? (; A = Tuple(array.(p["A"]))) : (;)
        return part(func, qm.step(getproperty(qm, V isa Vector ? :Evolve1D : :Evolve2D).split_step(g, V, p["dt"]; masses(p)..., pick(p, :g)..., A...), complex(start), p["steps"])[index(p)])
    elseif func == "phase_space.wigner"
        g = qm.PeriodicGrid(n = p["n"], length = p["length"])
        psi = qm.psi.(qm.Packets.free_gaussian(; pick(p, :sigma0, :x0, :k0)...), g.x)
        return qm.PhaseSpace.wigner(psi, g, [p["p"]]; hbar = p["hbar"])[p["at"]+1, 1]
    elseif family == "cat"
        c = qm.PhaseSpace.cat(complex(p["alpha"]...); pick(p, :phase, :kappa, :omega)..., masses(p)...)
        name == "wigner" && return only(qm.wigner(c, [p["x"]], [p["p"]], p["t"]))
        return name == "density" ? qm.density(c, p["x"], p["t"]) : getproperty(qm, Symbol(name))(c, p["t"])
    elseif family == "hydrogen"
        h = qm.hydrogen(; pick(p, :Z, :k)..., (haskey(p, "Z") ? masses(p) : (;))...)
        endswith(name, "_matrix") && return real(qm.position_matrix(h, p["s1"], p["s2"])[findfirst(name[1], "xyz")])
        name == "polar" && return qm.polar(h, p["l"], p["m"], p["u"])
        return getproperty(qm, Symbol(name))(h, (p[key] for key in ("n", "l", "r") if haskey(p, key))...)
    elseif family == "qubit"
        name == "rotate" && return qm.Qubit.rotate(p["v"]; pick(p, :omega, :delta, :phase, :t)...)[findfirst(p["axis"], "xyz")][1]
        return getproperty(qm.Qubit, Symbol(name))(; pick(p, :omega, :delta, :t, :wait)...)
    elseif family == "bell"
        return name == "pp" ? qm.Bell.probabilities(p["a"], p["b"], p["visibility"]).pp : qm.Bell.local_correlation(p["a"], p["b"])
    elseif family == "eraser"
        return getproperty(qm.joint(qm.Eraser.slits(; grid_of(p)...), p["x"]; pick(p, :theta, :phase, :coherence)...), Symbol(name))
    elseif family == "ghost"
        s = getproperty(qm.Ghost, Symbol(p["kind"]))(delta = p["delta"], spread = p["spread"])
        name == "joint" && return qm.joint(s, p["plane"], p["first"], p["second"])
        return only(qm.image(s, p["plane"], p["rects"], [p["x"]], [p["y"]]))
    elseif family == "paths"
        startswith(name, "kernel") && return part(func, qm.kernel(qm.Paths.free(; t = p["t"], masses(p)...), p["a"], p["b"]))
        startswith(name, "mean_arrow") && return part(func, qm.Paths.mean_arrow(p["kinks"], p["spread"]))
        return part(func, qm.opening(qm.Paths.kinked(; pick(p, :t1, :t2)..., masses(p)...), p["a"], p["b"], p["y0"], p["y1"]))
    elseif family == "hom"
        name == "classical" && return qm.Hom.classical(p["overlap"]; reflectivity = p["reflectivity"])
        v = qm.Hom.overlap(p["delay"]; pick(p, :sigma, :detuning, :angle, :purity)...)
        return name == "overlap" ? v : qm.Hom.probabilities(v; pick(p, :reflectivity, :statistics)...).coincidence
    elseif family == "frames"
        table(key) = permutedims(reduce(hcat, Vector{Float64}.(p[key])))
        seen = qm.Frames.change(complex.(table("re"), table("im")))
        return name == "purity" ? qm.Frames.purity(seen) : real(seen[index(p)])
    elseif family == "lattice"
        l = qm.Lattice.optical(; pick(p, :depth, :d)..., masses(p)...)
        name in ("width", "gap") && return getproperty(l, Symbol(name))
        return getproperty(qm, Symbol(name))(l, (p[key] for key in ("k", "band", "force") if haskey(p, key))...)
    elseif family == "grover"
        s = qm.Grover.search(p["items"]; marked = p["marked"])
        name == "success" && return qm.success(s, p["steps"])
        name == "classical" && return qm.classical(s, p["looks"])
        return part(func, getproperty(qm.amplitudes(s, p["steps"]), Symbol(name[1:end-3])))
    elseif family == "shor"
        name == "chance" && return qm.Shor.chance(p["base"], p["modulus"], p["qubits"])
        r = qm.Shor.register(period = p["period"], qubits = p["qubits"])
        return name == "probability" ? qm.probability(r, p["reading"]) : part(func, qm.amplitude(r, p["reading"]; offset = p["offset"], teeth = p["teeth"]))
    elseif family == "ions"
        g = qm.Ions.gate(; pick(p, :coupling, :detuning, :nbar)...)
        startswith(name, "displacement") && return part(func, qm.displacement(g, p["t"]))
        return name in ("fidelity", "phase") ? getproperty(qm, Symbol(name))(g, p["t"]) : getproperty(qm.populations(g, p["t"]), Symbol(name))
    elseif family == "zeno"
        name in ("driven", "population") || (d = qm.Zeno.decay(; pick(p, :rate, :width, :detuning)...))
        name == "watched" && return qm.watched(d, p["t"], p["n"])
        startswith(name, "amplitude") && return part(func, qm.amplitude(d, p["t"]))
        return getproperty(qm.Zeno, Symbol(name))(p["n"], p["angle"])
    elseif family == "hbt"
        l = qm.Hbt.length(; pick(p, :size, :t)..., masses(p)...)
        name == "filling" && return qm.Hbt.filling(p["density"], l; axes = p["axes"])
        return qm.Hbt.g2(p["distance"], l; pick(p, :statistics, :blur, :axes)...)
    elseif family == "spin"
        name == "rotation" && return qm.Spin.rotation(p["j"], p["angle"])[index(p)]
        startswith(name, "matrices") && return part(name, getproperty(qm.Spin.matrices(p["j"]), Symbol(p["axis"]))[index(p)])
        name == "kernel" && return qm.Spin.kernel(p["j"], get(p, "s", 0))[p["at"]+1]
        if haskey(p, "field")
            twist = permutedims(reduce(hcat, Vector{Float64}.(p["twist"])))
            state = qm.Spin.evolve(qm.Spin.rotation(p["n"] / 2, π / 2)[:, 1], p["t"]; field = Float64.(p["field"]), twist)
            startswith(name, "evolve") && return part(func, state[p["at"]+1])
            what = Symbol(split(name, ".")[2])
            startswith(name, "moments") && return getproperty(qm.Spin.moments(state), what)[(p["at"] .+ 1)...]
            return getproperty(qm.Spin.squeezing(state), what)
        end
        return getproperty(qm.Spin.twist(p["n"], p["angle"]), Symbol(split(name, ".")[2]))
    elseif func == "teleport.swap"
        return qm.Teleport.swap(p["first"], p["second"])[p["answer"]+1, findfirst(p["axis"], "xyz")][1]
    elseif func == "teleport.intact"
        return qm.Teleport.intact(p["quality"], p["qubits"])
    elseif func == "teleport.register"
        there = qm.Teleport.register(complex.(p["re"], p["im"]), Int.(p["answers"]))
        entry = there[p["at"][1]+1] * conj(there[p["at"][2]+1])
        return p["part"] == "re" ? real(entry) : imag(entry)
    elseif family == "teleport"
        return qm.Teleport.arrows(p["v"], p["quality"])[p["answer"]+1, findfirst(p["axis"], "xyz")][1]
    elseif family == "bragg"
        m, psi = qm.amplitudes(qm.Bragg.pulse(; pick(p, :order, :rabi, :width, :shape, :zeros, :tones)..., step = 0.005), p["offset"])
        at(order) = psi[findfirst(==(order), m)]
        return name == "share" ? abs2(at(p["m"])) : angle(at(p["order"]) / at(-p["order"]))
    elseif func == "fermi.integral"
        return qm.Fermi.integral(p["order"], p["u"])
    elseif family == "fermi"
        trap = qm.Fermi.trap(; pick(p, :atoms, :axial, :radial)..., masses(p)...)
        name == "occupation" && return qm.occupation(trap, p["E"], p["t"])
        name == "cloud" && return qm.cloud(trap, p["t"], p["flight"])[1]
        name == "column" && return only(qm.column(trap, [p["x"]], [p["y"]], p["t"]))
        return getproperty(qm, Symbol(name))(trap, p["t"])
    elseif func == "condensate.polylog"
        return qm.Condensate.polylog(p["order"], p["z"])
    elseif family == "condensate"
        trap = qm.Condensate.trap(; pick(p, :atoms, :axial, :radial, :a)..., masses(p)...)
        name == "scales" && return qm.scales(trap, p["flight"])[p["along"] == "axial" ? 1 : 2]
        name == "fraction" && return qm.fraction(trap, p["t"])
        return only(getproperty(qm.column(trap, [p["x"]], [p["y"]], p["t"]), Symbol(name)))
    end
    return error("the reference table has $func, and this file does not know it: add it here, or its module to LEFT_OUT")
end

"The rows of the table: `id, func, params, expected, rtol, atol`, with the parameters as quoted JSON."
function rows()
    lines = readlines(joinpath(@__DIR__, "..", "..", "oracle", "oracle.csv"))
    return map(lines[2:end]) do line
        m = match(r"^([^,]*),([^,]*),(\"(?:[^\"]|\"\")*\"|[^,]*),([^,]*),([^,]*),([^,]*)$", line)
        id, func, params, numbers... = m.captures
        p = JSON.parse(startswith(params, '"') ? replace(params[2:end-1], "\"\"" => "\"") : params)
        return (; id, func, p, zip((:expected, :rtol, :atol), parse.(Float64, numbers))...)
    end
end

@testset "reference table" begin
    table = rows()
    @test length(table) > 500
    @testset "$(r.id)" for r in table
        split(r.func, ".")[1] in LEFT_OUT && continue
        @test abs(evaluate(r.func, r.p) - r.expected) <= r.atol + r.rtol * abs(r.expected)
    end
end
