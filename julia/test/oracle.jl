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

function evaluate(func, p)
    family, name = split(func, "."; limit = 2)
    if family == "units"
        system, field = split(name, ".")
        return getproperty(getproperty(qm.Units, Symbol(system)), Symbol(field))
    elseif family in ("infinite", "finite", "harmonic")
        w = getproperty(qm.Wells, Symbol(family))(; pick(p, :L, :V0, :a, :omega)..., masses(p)...)
        name == "count" && return w.count
        name == "uncertainty" && return qm.sigma_x(w, p["n"]) * qm.sigma_p(w, p["n"])
        return getproperty(qm, Symbol(name))(w, (p[key] for key in ("n", "i", "j", "x") if haskey(p, key))...)
    elseif family in ("barrier", "well", "step")
        return getproperty(qm, Symbol(name))(getproperty(qm.Scatter, Symbol(family))(; pick(p, :V0, :a)...), p["E"])
    elseif family == "piecewise"
        return qm.solve(qm.Scatter.piecewise(edges = p["edges"], V = p["V"]), p["E"]).T
    elseif family == "gaussian"
        g = qm.Packets.free_gaussian(; pick(p, :sigma0, :x0, :k0)..., masses(p)...)
        name == "sigma" && return qm.sigma(g, p["t"])
        return part(func, startswith(name, "psi") ? qm.psi(g, p["x"], p["t"]) : qm.phi(g, p["k"]))
    elseif family == "box"
        b = qm.Fourier.box(a = p["a"])
        return name == "phi" ? qm.phi(b, p["k"]) : qm.series_coeff(b, p["n"], p["L"])
    elseif startswith(family, "superpose")
        s = qm.superpose(haskey(p, "L") ? qm.Wells.infinite(L = p["L"]) : qm.Wells.harmonic(omega = p["omega"]), Float64.(p["coeffs"]))
        return name == "mean_x" ? qm.mean_x(s, p["t"]) : getproperty(s, Symbol(name))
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
        return qm.energy(qm.Lattice.optical(; pick(p, :depth, :d)..., masses(p)...), p["k"], p["band"])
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
        return name == "fidelity" ? qm.fidelity(g, p["t"]) : getproperty(qm.populations(g, p["t"]), Symbol(name))
    elseif family == "zeno"
        name == "watched" && return qm.watched(qm.Zeno.decay(; pick(p, :rate, :width, :detuning)...), p["t"], p["n"])
        return getproperty(qm.Zeno, Symbol(name))(p["n"], p["angle"])
    elseif family == "hbt"
        return qm.Hbt.g2(p["distance"], qm.Hbt.length(; pick(p, :size, :t)..., masses(p)...); pick(p, :statistics, :blur, :axes)...)
    elseif family == "spin"
        name == "rotation" && return qm.Spin.rotation(p["j"], p["angle"])[index(p)]
        name == "kernel" && return qm.Spin.kernel(p["j"])[p["at"]+1]
        return getproperty(qm.Spin.twist(p["n"], p["angle"]), Symbol(split(name, ".")[2]))
    elseif family == "teleport"
        return qm.Teleport.arrows(p["v"], p["quality"])[p["answer"]+1, findfirst(p["axis"], "xyz")][1]
    elseif family == "bragg"
        m, psi = qm.amplitudes(qm.Bragg.pulse(; pick(p, :order, :rabi, :width, :shape, :zeros, :tones)..., step = 0.005), p["offset"])
        at(order) = psi[findfirst(==(order), m)]
        return name == "share" ? abs2(at(p["m"])) : angle(at(p["order"]) / at(-p["order"]))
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
