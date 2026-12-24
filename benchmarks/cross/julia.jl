# Cross-language QMKit benchmark: the Julia package.
using FFTW
using LinearAlgebra
FFTW.set_num_threads(1)
BLAS.set_num_threads(1)

ROOT = abspath(joinpath(@__DIR__, "..", ".."))
push!(LOAD_PATH, joinpath(ROOT, "julia", "src"))
import QMKit as qm

repeats = length(ARGS) >= 1 ? parse(Int, ARGS[1]) : 5
warmups = length(ARGS) >= 2 ? parse(Int, ARGS[2]) : 2
repeats >= 1 && warmups >= 1 || error("positive repeats/warmups required")

rows = Any[]

median(values) = (ordered = sort(values); mid = length(ordered) ÷ 2; isodd(length(ordered)) ? ordered[mid + 1] : 0.5 * (ordered[mid] + ordered[mid + 1]))

function json_escape(s)
    replace(string(s), "\\" => "\\\\", "\"" => "\\\"")
end

function json(value)
    if value === nothing
        "null"
    elseif value isa Bool
        value ? "true" : "false"
    elseif value isa Number
        isfinite(value) ? string(value) : error("nonfinite $value")
    elseif value isa AbstractString
        "\"" * json_escape(value) * "\""
    elseif value isa AbstractDict
        "{" * join(["$(json(string(k))): $(json(v))" for (k, v) in value], ", ") * "}"
    elseif value isa NamedTuple
        json(Dict(string(k) => getfield(value, k) for k in keys(value)))
    elseif value isa AbstractVector || value isa Tuple
        "[" * join(json.(collect(value)), ", ") * "]"
    else
        json(string(value))
    end
end

function measure(case, params, run, check)
    for _ in 1:warmups
        run()
    end
    samples = Float64[]
    out = nothing
    for _ in 1:repeats
        start = time_ns()
        out = run()
        push!(samples, (time_ns() - start) / 1e6)
    end
    got = check(out)
    all(isfinite, (median(samples), values(got)...)) || error("nonfinite $case")
    push!(rows, Dict(
        "case" => case,
        "params" => params,
        "samples_ms" => samples,
        "median_ms" => median(samples),
        "min_ms" => minimum(samples),
        "max_ms" => maximum(samples),
        "spread_ms" => maximum(samples) - minimum(samples),
        "check" => got,
    ))
end

function gaussian(x, t, sigma, x0, k)
    z = 1 + im * t / (2 * sigma^2)
    ((2 * pi * sigma^2)^(-0.25) / sqrt(z)) .* exp.(-(x .- x0 .- k * t) .^ 2 ./ (4 * sigma^2 * z) .+ im * k .* (x .- x0 .- k * t / 2))
end

function wave_check(psi, exact, measure)
    err = sqrt(sum(abs2, psi .- exact) * measure)
    Dict("l2" => err, "norm" => sum(abs2, psi) * measure)
end

for n in (64, 128, 256, 512, 1024)
    grid = qm.PeriodicGrid(n = n, length = 32)
    x = collect(grid.x)
    psi0 = gaussian(x, 0, 0.6, -4, 5)
    exact = gaussian(x, 1, 0.6, -4, 5)
    V = zeros(n)
    measure("free1d", Dict("n" => n, "dt" => 0.01, "steps" => 100),
        () -> qm.step(qm.Evolve1D.split_step(grid, V, 0.01), psi0, 100),
        value -> wave_check(value, exact, grid.dx))
end

let
    grid = qm.PeriodicGrid(n = 512, length = 20)
    x = collect(grid.x)
    psi0 = pi^(-0.25) .* exp.(-x .^ 2 ./ 2)
    exact = psi0 .* exp(-im)
    V = 0.5 .* x .^ 2
    for steps in (10, 20, 40, 80, 160)
        dt = 2 / steps
        measure("harmonic1d_time", Dict("n" => 512, "dt" => dt, "steps" => steps),
            () -> qm.step(qm.Evolve1D.split_step(grid, V, dt), psi0, steps),
            value -> wave_check(value, exact, grid.dx))
    end
end

for n in (32, 64, 128, 256)
    grid = qm.Grid2D(n = n, length = 24)
    x, y = collect(grid.x), collect(grid.y)
    psi0 = gaussian(x, 0, 0.7, -3, 2) * transpose(gaussian(y, 0, 0.8, 1, -1))
    exact = gaussian(x, 1, 0.7, -3, 2) * transpose(gaussian(y, 1, 0.8, 1, -1))
    V = zeros(n, n)
    measure("free2d", Dict("n" => n, "dt" => 0.025, "steps" => 40),
        () -> qm.step(qm.Evolve2D.split_step(grid, V, 0.025), psi0, 40),
        value -> wave_check(value, exact, grid.dA))
end

for n in (63, 127, 255, 511, 1023)
    grid = qm.DirichletGrid(n = n, x_min = 0, x_max = 1)
    continuum = [(pi * k)^2 / 2 for k in 1:3]
    V = zeros(n)
    measure("eigen1d_box", Dict("n" => n, "count" => 3),
        () -> qm.Solve1D.eigen(V, grid; count = 3),
        value -> Dict("energy0" => value.energies[1], "rel" => maximum(abs.(value.energies ./ continuum .- 1))))
end

for n in (12, 24, 48, 72)
    grid = qm.Grid2D(n = n, length = (3, 2))
    V = zeros(n, n)
    levels = 1:(n - 1)
    continuum = sort([((pi * i) / 3)^2 / 2 + ((pi * j) / 2)^2 / 2 for i in levels for j in levels])[1:6]
    measure("eigen2d_box", Dict("n" => n, "count" => 6),
        () -> qm.Solve2D.eigen(V, grid; count = 6),
        value -> Dict("energy0" => value.energies[1], "rel" => maximum(abs.(value.energies ./ continuum .- 1))))
end

width = 1.3
energies = repeat([0.2, 0.8, 1.0, 1.0 + 1e-10, 1.2, 4.0], 20)
function barrier_ref(E)
    z = E - 1
    z == 0 && return 1 / (1 + width^2 / 2)
    w = sqrt(2 * abs(z)) * width
    v = z < 0 ? sinh(w) : sin(w)
    1 / (1 + v^2 / (4 * E * abs(z)))
end
expected = barrier_ref.(energies)
measure("rectangular_barrier", Dict("energies" => length(energies), "height" => 1, "width" => width),
    () -> begin
        barrier = qm.Scatter.piecewise(edges = [0, width], V = [0, 1, 0])
        [qm.solve(barrier, E) for E in energies]
    end,
    out -> Dict(
        "T" => out[6].T,
        "max_abs" => maximum(abs(out[i].T - expected[i]) for i in eachindex(out)),
        "flux" => maximum(abs(shot.T + shot.R - 1) for shot in out),
    ))

P_REF = 0.88335341101115
for step in (0.1, 0.05, 0.025, 0.0125, 0.00625)
    measure("bragg_square", Dict("order" => 1, "rabi" => 4, "width" => 0.8, "offset" => 0.13, "step" => step),
        () -> qm.amplitudes(qm.Bragg.pulse(order = 1, rabi = 4, width = 0.8, shape = :square, step = step), 0.13),
        out -> begin
            i = findfirst(==(1), out.orders)
            transfer = abs2(out.psi[i])
            Dict("transfer" => transfer, "abs_err" => abs(transfer - P_REF))
        end)
end

function vortices_for(n)
    side = 0.89 * n
    place(i, by) = (((i * by) % 1) - 0.5) * 0.9 * side
    [(x = place(i + 0.5, 0.7548776662466927), y = place(i + 0.5, 0.5698402909980532), sign = isodd(i) ? 1 : -1) for i in 0:47]
end

function fluid_start(n)
    grid = qm.Grid2D(n = n, length = n)
    gas = qm.Fluid.gas(grid)
    side = 0.89 * n
    V = qm.Fluid.box(grid, side, 5)
    still = qm.settle(gas, sqrt.(max.(1 .- V, 0)), V, 4)
    psi = qm.settle(gas, qm.imprint(gas, still, vortices_for(n), side), V, 2)
    grid, gas, V, psi
end

for (n, steps) in ((128, 80), (256, 80))
    grid, gas, V, psi = fluid_start(n)
    measure("fluid_evolve", Dict("n" => n, "dt" => 0.25, "steps" => steps),
        () -> qm.step(qm.Evolve2D.split_step(grid, V, 0.25; g = 1), psi, steps),
        value -> Dict("energy" => qm.energy(gas, value; V), "vortices" => length(qm.vortices(gas, value)), "norm" => grid.dA * sum(abs2, value)))
    evolved = qm.step(qm.Evolve2D.split_step(grid, V, 0.25; g = 1), psi, steps)
    measure("fluid_spectra", Dict("n" => n),
        () -> qm.spectra(gas, evolved),
        out -> Dict("sound" => sum(out.sound), "vortical" => sum(out.vortical), "rings" => length(out.k)))
end

revision = try
    strip(read(`git -C $ROOT rev-parse HEAD`, String))
catch
    nothing
end

println(json(Dict(
    "schema" => 2,
    "track" => "julia",
    "source_revision" => revision,
    "runtime" => string(VERSION),
    "platform" => string(Sys.KERNEL, " ", Sys.MACHINE),
    "cpu" => Sys.CPU_NAME,
    "warmups" => warmups,
    "repeats" => repeats,
    "fftw_threads" => FFTW.get_num_threads(),
    "blas_threads" => BLAS.get_num_threads(),
    "rows" => rows,
)))
