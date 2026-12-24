# Runner of tools/bench.py for the Julia package:  julia --project=julia julia.jl cases.txt repeats warmups min_ms
using FFTW, LinearAlgebra
FFTW.set_num_threads(1)
BLAS.set_num_threads(1)
import QMKit as qm

const path = ARGS[1]
const repeats, warmups = parse.(Int, ARGS[2:3])
const min_ms = parse(Float64, ARGS[4])

"Milliseconds that one of `calls` calls takes."
function batch(run, calls)
    start = time_ns()
    for _ in 1:calls
        run()
    end
    (time_ns() - start) / 1e6 / calls
end

function measure(run)
    batch(run, 1)
    calls = 1
    for _ in 0:warmups    # each a better guess of how many calls last min_ms
        calls = max(1, ceil(Int, min_ms / max(batch(run, calls), 1e-6)))
    end
    samples = [batch(run, calls) for _ in 1:repeats]
    calls, samples, run()
end

gaussian(x, t, sigma, x0, k) = (z = 1 + im * t / (2 * sigma^2);
    (2pi * sigma^2)^-0.25 / sqrt(z) .* exp.(-(x .- x0 .- k * t) .^ 2 ./ (4 * sigma^2 * z) .+ im * k .* (x .- x0 .- k * t / 2)))
wave_check(exact, cell) = psi -> ["l2" => sqrt(sum(abs2, psi .- exact) * cell), "norm" => sum(abs2, psi) * cell]
level_check(continuum) = out -> ["energy0" => out.energies[1], "rel" => maximum(abs.(out.energies ./ continuum .- 1))]

function free1d(; n, dt, steps)
    grid = qm.PeriodicGrid(; n, length = 32)
    x, V = collect(grid.x), zeros(n)
    psi0 = gaussian(x, 0, 0.6, -4, 5)
    () -> qm.step(qm.Evolve1D.split_step(grid, V, dt), psi0, steps), wave_check(gaussian(x, dt * steps, 0.6, -4, 5), grid.dx)
end
function harmonic1d(; n, dt, steps)
    grid = qm.PeriodicGrid(; n, length = 20)
    x = collect(grid.x)
    V, psi0 = x .^ 2 ./ 2, pi^-0.25 .* exp.(-x .^ 2 ./ 2)
    () -> qm.step(qm.Evolve1D.split_step(grid, V, dt), psi0, steps), wave_check(psi0 .* cis(-dt * steps / 2), grid.dx)
end
function free2d(; n, dt, steps)
    grid = qm.Grid2D(; n, length = 24)
    at(t) = gaussian(collect(grid.x), t, 0.7, -3, 2) * transpose(gaussian(collect(grid.y), t, 0.8, 1, -1))
    V, psi0 = zeros(n, n), at(0)
    () -> qm.step(qm.Evolve2D.split_step(grid, V, dt), psi0, steps), wave_check(at(dt * steps), grid.dA)
end
function eigen1d(; n, count)
    grid, V = qm.DirichletGrid(; n, x_min = 0, x_max = 1), zeros(n)
    () -> qm.Solve1D.eigen(V, grid; count), level_check([(pi * j)^2 / 2 for j in 1:count])
end
function eigen2d(; n, count)
    grid, V = qm.Grid2D(; n, length = (3, 2)), zeros(n, n)
    () -> qm.Solve2D.eigen(V, grid; count), level_check(sort([(pi * i / 3)^2 / 2 + (pi * j / 2)^2 / 2 for i in 1:n-1 for j in 1:n-1])[1:count])
end
function barrier(; energies, width)
    each = [[0.2, 0.8, 1.0, 1.0 + 1e-10, 1.2, 4.0][mod1(i, 6)] for i in 1:energies]
    function right(e)
        e == 1 && return 1 / (1 + width^2 / 2)
        w = sqrt(2 * abs(e - 1)) * width
        1 / (1 + (e < 1 ? sinh(w) : sin(w))^2 / (4 * e * abs(e - 1)))
    end
    run() = (thing = qm.Scatter.piecewise(edges = [0, width], V = [0, 1, 0]); [qm.solve(thing, e) for e in each])
    run, out -> ["T" => out[end].T, "max_abs" => maximum(abs(s.T - right(e)) for (s, e) in zip(out, each)), "flux" => maximum(abs(s.T + s.R - 1) for s in out)]
end
bragg(; order, rabi, width, offset, step) = (() -> qm.amplitudes(qm.Bragg.pulse(; order, rabi, width, shape = :square, step), offset),
    out -> ["transfer" => abs2(out.psi[findfirst(==(order), out.orders)])])
function fluid_start(n)
    grid = qm.Grid2D(; n, length = n)
    gas, side = qm.Fluid.gas(grid), 0.89 * n
    V = qm.Fluid.box(grid, side, 5)
    place(i, by) = ((((i + 0.5) * by) % 1) - 0.5) * 0.9 * side
    vortices = [(x = place(i, 0.7548776662466927), y = place(i, 0.5698402909980532), sign = isodd(i) ? 1 : -1) for i in 0:47]
    still = qm.settle(gas, sqrt.(max.(1 .- V, 0)), V, 4)
    grid, gas, V, qm.settle(gas, qm.imprint(gas, still, vortices, side), V, 2)
end
function fluid(; n, dt, steps)
    grid, gas, V, psi = fluid_start(n)
    () -> qm.step(qm.Evolve2D.split_step(grid, V, dt; g = 1), psi, steps),
    out -> ["energy" => qm.energy(gas, out; V), "norm" => grid.dA * sum(abs2, out)]
end
function spectra(; n, dt, steps)
    grid, gas, V, psi = fluid_start(n)
    later = qm.step(qm.Evolve2D.split_step(grid, V, dt; g = 1), psi, steps)
    () -> qm.spectra(gas, later), out -> ["sound" => sum(out.sound), "vortical" => sum(out.vortical), "rings" => length(out.k)]
end

const CASES = Dict(string(f) => f for f in (free1d, harmonic1d, free2d, eigen1d, eigen2d, barrier, bragg, fluid, spectra))
number(text) = something(tryparse(Int, text), tryparse(Float64, text), Some(text))
json(x::Real) = isfinite(x) ? string(x) : error("not a number: $x")

rows = String[]
for (at, line) in enumerate(eachline(path))
    words = split(line)
    (isempty(words) || !haskey(CASES, words[1])) && continue
    settings = [Symbol(k) => number(v) for (k, v) in split.(words[2:end], "=")]
    run, check = CASES[words[1]](; settings...)
    calls, samples, out = measure(run)
    said = join(["\"$k\": $(json(v))" for (k, v) in check(out)], ", ")
    push!(rows, "{\"line\": $(at - 1), \"calls\": $calls, \"samples_ms\": [$(join(json.(samples), ", "))], \"check\": {$said}}")
end
println("{\"runtime\": \"Julia $VERSION\", \"rows\": [$(join(rows, ", "))]}")
