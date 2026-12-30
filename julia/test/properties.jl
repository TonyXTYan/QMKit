# What has to hold for any input: conservation, closed forms against simulations, and errors for bad input.

import QMKit as qm
import ForwardDiff, Random

const near = (a, b, atol) -> maximum(abs, a .- b) < atol
"The product of two free packets, `(sigma0, x0, k0)` along each axis: a closed form at every time."
function packet2d(g, t = 0; x = (1.2, -4.0, 2.0), y = (1.5, 1.0, -1.0), m = 1, hbar = 1)
    along(axis, (sigma0, x0, k0)) = qm.psi.(qm.Packets.free_gaussian(; sigma0, x0, k0, m, hbar), axis, t)
    return qm.product(g, along(g.x, x), along(g.y, y))
end

@testset "grids and transforms" begin
    rng = Random.Xoshiro(1)
    for n in (8, 64, 101, 300)
        g = qm.PeriodicGrid(n = n, length = 10, center = 1)
        @test g.x[1] ≈ -4 && g.k[n÷2+1] == 0 && step(g.k) ≈ 2π / 10 && length(g.x) == length(g.k) == n
        psi = randn(rng, ComplexF64, n)
        phi = qm.to_k(g, psi)
        @test sum(abs2, phi) * g.dk ≈ sum(abs2, psi) * g.dx rtol = 1e-12
        @test qm.from_k(g, phi) ≈ psi rtol = 1e-12
        d = qm.DirichletGrid(n = n, x_min = -1, x_max = 2)
        @test d.dx ≈ 3 / (n + 1) && d.x[1] ≈ -1 + d.dx && d.x[end] ≈ 2 - d.dx
        @test_throws ArgumentError qm.to_k(d, psi)
    end
    packet = qm.Packets.free_gaussian(sigma0 = 1.3, x0 = 0.9, k0 = 1.5)
    for n in (255, 256)
        g = qm.PeriodicGrid(n = n, length = 40, center = 0.7)
        phi = qm.to_k(g, qm.psi.(packet, g.x))
        @test near(phi, qm.phi.(packet, g.k), 1e-12)
        m = qm.moments_k(g, phi)
        @test m.mean ≈ 1.5 && m.sigma ≈ packet.sigma_k
    end
    g = qm.Grid2D(n = (128, 64), length = (30, 24))               # the sum of ψe^{−ikx} over x is the transform at k, and complex
    fx, fy = qm.Packets.free_gaussian(sigma0 = 1.3, x0 = 0.9, k0 = 0.8), qm.Packets.free_gaussian(sigma0 = 1.1, x0 = -0.4, k0 = -0.6)
    a, b = sqrt(2π) .* qm.phi.((fx, fy), 0.5)
    psi, other = qm.psi.(fx, g.x) .* cis.(-0.5 .* g.x), qm.psi.(fy, g.y) .* cis.(-0.5 .* g.y)
    @test abs(imag(a)) > 0.2
    @test qm.integrate(g.gx, psi) ≈ a rtol = 1e-12
    @test qm.integrate(g.gx, real(psi)) ≈ real(a) rtol = 1e-12
    @test qm.integrate(g, psi .* transpose(other)) ≈ a * b rtol = 1e-12
    @test qm.overlap(g.gx, psi, 2im .* psi) ≈ 2im rtol = 1e-12
    @test_throws ArgumentError qm.integrate(g.gx, psi[2:end])
    @test_throws ArgumentError qm.integrate(g, psi)
    worst = map((64, 128, 256)) do n                             # walls with edges anywhere between the points
        g = qm.PeriodicGrid(n = n, length = 16)
        maximum(range(-1.5, -1.2; length = 23)) do a
            c = qm.coverage(g, a, a + 3.47)
            @test qm.integrate(g, c) ≈ 3.47
            abs(qm.integrate(g, c .* cos.(1.3 .* g.x)) - (sin(1.3 * (a + 3.47)) - sin(1.3a)) / 1.3)
        end
    end
    @test worst[1] / worst[2] > 6 && worst[2] / worst[3] > 6     # third order
    g = qm.Grid2D(n = (64, 128), length = (24, 30), center = (0.5, 0))
    psi = packet2d(g)
    m = qm.moments(g, psi)
    @test collect(m) ≈ [1, -4, 1.2, 1, 1.5] rtol = 1e-8
    @test size(psi) == size(g) == (64, 128) && qm.norm(g, qm.normalize(g, 3psi)) ≈ 1
    @test qm.overlap(g, psi, 2im .* psi) ≈ 2im * qm.norm(g, psi)^2
    @test sum(qm.marginals(g, psi).y) * g.dy ≈ 1
    @test_throws ArgumentError qm.norm(g, zeros(128, 64))
    @test_throws ArgumentError qm.coverage(g.gx, 1, 1)
end

@testset "wells and superpositions" begin
    w = qm.Wells.infinite(L = 2, m = 0.5, hbar = 1.5)
    d = qm.DirichletGrid(n = 4000, x_min = 0, x_max = 2)
    m = qm.moments(d, qm.psi.(w, 3, d.x))
    @test m.norm ≈ 1 rtol = 1e-6
    @test m.mean ≈ qm.mean_x(w, 3) rtol = 1e-6
    @test m.sigma ≈ qm.sigma_x(w, 3) rtol = 1e-6
    @test qm.integrate(d, qm.psi.(w, 1, d.x) .* d.x .* qm.psi.(w, 2, d.x)) ≈ qm.x_matrix(w, 1, 2) rtol = 1e-6
    for (V0, a, m, hbar) in ((0.05, 0.1, 1, 1), (10, 1, 1, 1), (200, 5, 3, 0.5), (37, 2.2, 0.7, 1.9))
        f = qm.Wells.finite(; V0, a, m, hbar)
        @test f.count == length(qm.bound_states(f)) == ceil(Int, 2 * f.gamma0 / π)
        for s in qm.bound_states(f)
            (; l, kappa) = s
            miss = s.parity === :even ? l * sin(l * a) - kappa * cos(l * a) : l * cos(l * a) + kappa * sin(l * a)
            @test -V0 < s.E < 0 && abs(miss) < 1e-9 * (l + kappa + 1)
        end
    end
    for V0 in (1e-4, 1e-12, 1e-16, 1e-20)                                # wells that hardly hold
        @test qm.energy(qm.Wells.finite(; V0, a = 1), 1) ≈ -2V0^2 rtol = 4V0 + 1e-13
    end
    for quarters in 1:6, more in (0, 2.3e-16, 1e-15)                      # the last level just fits
        f = qm.Wells.finite(V0 = (quarters * π / 2)^2 / 2 * (1 + more), a = 1)
        @test all(s -> s.kappa > 0, qm.bound_states(f)) && isfinite(qm.psi(f, f.count, 4))
    end
    f = qm.Wells.finite(V0 = 20, a = 1)
    d = qm.DirichletGrid(n = 60000, x_min = -80, x_max = 80)
    states = [qm.psi.(f, n, d.x) for n in 1:f.count]
    @test all(abs(qm.integrate(d, a .* b) - (i == j)) < 1e-6 for (i, a) in enumerate(states), (j, b) in enumerate(states))
    ho = qm.Wells.harmonic(omega = 2, m = 0.5, hbar = 1.3)
    d = qm.DirichletGrid(n = 8000, x_min = -12 * ho.x0, x_max = 12 * ho.x0)
    @test qm.overlap(d, qm.psi.(ho, 7, d.x), qm.psi.(ho, 7, d.x)) ≈ 1 && abs(qm.overlap(d, qm.psi.(ho, 1, d.x), qm.psi.(ho, 7, d.x))) < 1e-9
    @test qm.sigma_x(ho, 0) * qm.sigma_p(ho, 0) ≈ 0.65
    high(T, n, x) = qm.psi(qm.Wells.harmonic(omega = T(1)), n, T(x))                             # where the Gaussian alone is 0
    @test high(Float64, 1000, 40) ≈ high(BigFloat, 1000, 40) ≈ 0.172250520732792
    @test high(Float32, 100, 15) ≈ 0.012191742f0 rtol = 1e-4
    line = range(-60, 60; length = 20001)
    @test sum(abs2, high.(Float64, 1000, line)) * step(line) ≈ 1

    w = qm.Wells.infinite(L = 2, m = 1.5, hbar = 0.8)
    s = qm.superpose(w, [0.3, 0, 1im, -0.5, 0.2 + 0.1im, 0.7])
    x, revival = range(0, 2; length = 41), 2π * w.hbar / qm.energy(w, 1)
    rows = qm.psi_map(s, x, [0, 0.137, revival / 2, revival])
    @test size(rows) == (4, 41) && near(rows[2, :], qm.psi.(s, x, 0.137), 1e-12)
    @test near(rows[4, :], rows[1, :], 1e-11) && near(rows[3, :], -reverse(rows[1, :]), 1e-11)
    s = qm.superpose(qm.Wells.harmonic(omega = 3), [1, 1])
    @test s.mean_energy ≈ 3 && qm.beat_period(s, 0, 1) ≈ 2π / 3 && qm.mean_x(s, π / 3) ≈ -1 / sqrt(6)
    s = qm.superpose(f, [1, 1im])
    @test s.mean_energy ≈ (qm.energy(f, 1) + qm.energy(f, 2)) / 2
    for bad in (() -> qm.mean_x(s), () -> qm.superpose(f, [0, 0]), () -> qm.energy(f, 9), () -> qm.energy(ho, -1), () -> qm.energy(w, 0),
                () -> qm.Wells.finite(V0 = -5, a = 1), () -> qm.Fourier.series_coeff(qm.Fourier.box(a = 1), 1, 1))
        @test_throws ArgumentError bad()
    end
end

@testset "scattering" begin
    for (V0, a, E) in ((0.1, 3, 0.01), (6, 0.5, 4.5), (6, 0.5, 6), (20, 3, 5), (4, 1.3, 39))
        b, w = qm.Scatter.barrier(; V0, a), qm.Scatter.well(; V0, a)
        s = qm.solve(qm.Scatter.piecewise(edges = [0, a], V = [0, V0, 0]), E)
        @test s.T ≈ qm.T(b, E) rtol = 1e-9
        @test s.T + s.R ≈ 1 && qm.T(b, E) + qm.R(b, E) ≈ 1
        @test qm.solve(qm.Scatter.piecewise(edges = [-a, a], V = [0, -V0, 0]), E).T ≈ qm.T(w, E) rtol = 1e-9
        for V in (V0, -V0)
            @test qm.solve(qm.Scatter.piecewise(edges = [0], V = [0, V]), E).T ≈ qm.T(qm.Scatter.step(V0 = V), E) atol = 1e-15
        end
    end
    edges, V, E, h = [-1, 0, 0.7], [0, -2, 3, 0.5], 1.4, 1e-4
    s = qm.solve(qm.Scatter.piecewise(; edges, V), E)
    @test all(abs(qm.psi(s, e - 1e-9) - qm.psi(s, e + 1e-9)) < 1e-7 for e in edges)
    for (x, v) in zip((-3, -0.5, 0.35, 2), V)
        @test abs(-(qm.psi(s, x + h) - 2 * qm.psi(s, x) + qm.psi(s, x - h)) / 2h^2 + (v - E) * qm.psi(s, x)) < 1e-5
    end
    @test_throws ArgumentError qm.T(qm.Scatter.well(V0 = 1, a = 1), 0)
    @test_throws ArgumentError qm.Scatter.piecewise(edges = [0, 1], V = [0, 1])
    @test_throws ArgumentError qm.Scatter.piecewise(edges = [1, 1], V = [0, 1, 0])
end

@testset "eigenstates" begin
    w = qm.Wells.infinite(L = 1)
    errors = map((99, 199, 399)) do n
        d = qm.DirichletGrid(n = n, x_min = 0, x_max = 1)
        found = qm.Solve1D.eigen(zeros(n), d; count = 3)
        @test all(near(found.states[i], qm.psi.(w, i, d.x), 0.05) for i in 1:3)
        abs(found.energies[3] - qm.energy(w, 3))
    end
    @test 3.8 < errors[1] / errors[2] < 4.2 && 3.8 < errors[2] / errors[3] < 4.2
    d = qm.DirichletGrid(n = 400, x_min = 0, x_max = 1)
    miss(E) = qm.Solve1D.shoot(zeros(400), d, E).mismatch
    @test all(miss(0.99 * qm.energy(w, n)) * miss(1.01 * qm.energy(w, n)) < 0 for n in 1:3) && abs(miss(qm.energy(w, 2))) < 1e-6
    @test_throws ArgumentError qm.Solve1D.eigen(zeros(3), d)
end

@testset "eigenstates between walls of any shape" begin
    for (n, len) in (((24, 24), (3, 3)), ((20, 60), (1, 4)), ((5, 4), (1, 1)))      # a box the size of the grid: the stencil in closed form
        g = qm.Grid2D(n = n, length = len)
        a, b = (1.69 / (0.7 * (s / k)^2) .* (1 .- cospi.((1:k-1) ./ k)) for (k, s) in zip(n, len))
        want = sort(vec(a .+ b'))
        count = min(20, Base.length(want))
        found = qm.Solve2D.eigen(zeros(n), g; m = 0.7, hbar = 1.3, count)
        @test found.energies ≈ want[1:count] rtol = 1e-11
        @test all(abs(qm.overlap(g, found.states[p], found.states[q]) - (p == q)) < 1e-10 for p in 1:count, q in 1:count)
    end
    h = 1 / 45
    zeros_ = [2.404825557695773, 3.831705970207512, 3.831705970207512, 5.135622301840683, 5.135622301840683, 5.520078110286311]
    for (step, inside, want) in ((2h, (x, y) -> 1 - hypot(x, y), zeros_ .^ 2 ./ 2),
        (h, (x, y) -> min(x + 0.5, y + 0.5, -(x + y) / sqrt(2)), [5, 10, 13, 17, 20, 25] .* (pi^2 / 2)))
        g = qm.Grid2D(n = 70, length = 70 * step, center = (0.31 * step, 0.17 * step))
        region = inside.(g.x, g.y')
        found = qm.Solve2D.eigen(zeros(70, 70), g, region; count = 6)
        off = abs.(found.energies ./ want .- 1)
        @test maximum(off) < 0.007 && off[1] < 0.0015
        @test all(near(qm.norm(g, psi), 1, 1e-12) && all(psi[region.<=0] .== 0) for psi in found.states)
    end
    g, V = qm.Grid2D(n = (8, 6), length = 4), zeros(8, 6)
    for bad in (() -> qm.Solve2D.eigen(zeros(6, 8), g), () -> qm.Solve2D.eigen(V, g, ones(6, 8)), () -> qm.Solve2D.eigen(V, g; m = 0),
                () -> qm.Solve2D.eigen(V, g; count = 0), () -> qm.Solve2D.eigen(V, g; count = 36), () -> qm.Solve2D.eigen(V, g, V))
        @test_throws ArgumentError bad()
    end
    @test qm.Solve2D.eigen(zeros(Float32, 8, 6), g).energies ≈ qm.Solve2D.eigen(V, g).energies
end

@testset "evolution in one dimension" begin
    g = qm.PeriodicGrid(n = 1024, length = 80)
    packet = qm.Packets.free_gaussian(sigma0 = 1, x0 = -10, k0 = 2)
    @test near(qm.step(qm.Evolve1D.split_step(g, zeros(1024), 0.01), qm.psi.(packet, g.x), 300), qm.psi.(packet, g.x, 3), 1e-10)
    g = qm.PeriodicGrid(n = 512, length = 40)
    V, start = 0.15 .* g.x .^ 2, qm.psi.(qm.Packets.free_gaussian(sigma0 = 1, x0 = 3), g.x)
    run(dt, steps, psi = start) = qm.step(qm.Evolve1D.split_step(g, V, dt), psi, steps)
    there = run(0.01, 200)
    @test qm.norm(g, there) ≈ 1 rtol = 1e-12
    @test near(run(-0.01, 200, there), start, 1e-11)
    exact = run(0.0005, 4000)
    @test 3.5 < maximum(abs, run(0.02, 100) - exact) / maximum(abs, there - exact) < 4.5       # second order
    same = copy(start)
    @test qm.step!(same, qm.Evolve1D.split_step(g, V, 0.01), 200) === same && same == there
    light = qm.Evolve1D.split_step(g, Float32.(V), 0.01)                                       # single precision throughout
    @test eltype(qm.step(light, start, 200)) == ComplexF32 && near(qm.step(light, start, 200), there, 1e-4)
    # The README's example.
    g = qm.PeriodicGrid(n = 512, length = 80)
    packet = qm.Packets.free_gaussian(sigma0 = 1, x0 = -15, k0 = 3)
    psi = qm.step(qm.Evolve1D.split_step(g, 6 .* qm.coverage(g, 0, 0.5), 0.005), qm.psi.(packet, g.x), 2000)
    @test qm.integrate(g, abs2.(psi) .* (g.x .> 0.5)) ≈ 0.4409 atol = 5e-5
    mask = qm.Evolve1D.absorbing_mask(g, 10)
    @test maximum(mask) == 1 && mask[1] < 0.02 && mask[257] == 1
end

@testset "one-dimensional fields and waves fit the grid" begin
    grid = qm.PeriodicGrid(n = 4, length = 4)
    V, mask = zeros(4), fill(0.5, 4)
    stepper = qm.Evolve1D.split_step(grid, V, 0.01; mask)
    for bad in (zeros(3), zeros(5), zeros(1, 4), zeros(4, 1))
        @test_throws ArgumentError qm.Evolve1D.split_step(grid, bad, 0.01)
        @test_throws ArgumentError qm.Evolve1D.split_step(grid, V, 0.01; mask = bad)
        @test_throws ArgumentError qm.step(stepper, bad)
    end
    @test near(qm.step(stepper, fill(1 + 1im, 4), 2), fill(0.25 + 0.25im, 4), 1e-12)
end

@testset "evolution in two dimensions" begin
    g = qm.Grid2D(n = (128, 256), length = (56, 64))
    m, hbar = 0.7, 1.3
    s = qm.Evolve2D.split_step(g, zeros(size(g)), 0.02; m, hbar)
    @test near(qm.step(s, packet2d(g; m, hbar), 50), packet2d(g, 1; m, hbar), 1e-9)

    g = qm.Grid2D(n = 64, length = 24)
    mask = qm.Evolve2D.absorbing_mask(g, (6, 4))
    start = qm.normalize(g, packet2d(g; x = (1.2, 0, 3), y = (1.5, 0, 1)))
    s, lost = qm.Evolve2D.split_step(g, zeros(64, 64), 0.02; mask), zeros(64, 64)
    psi = qm.step(s, start, 250; absorbed = lost)
    @test qm.norm(g, psi)^2 < 0.2
    @test qm.norm(g, psi)^2 + qm.integrate(g, lost) ≈ 1 rtol = 1e-12

    # A pure gauge changes only the phase.
    g = qm.Grid2D(n = (128, 64), length = (30, 24))
    m, hbar, kx, ky, x, y = 0.8, 1.3, 2π / 30, 2π / 24, g.x, g.y'
    chi = 1.5 .* sin.(kx .* x) .* cos.(ky .* y) .+ kx .* x
    A = (hbar .* (1.5kx .* cos.(kx .* x) .* cos.(ky .* y) .+ kx), -hbar * 1.5ky .* sin.(kx .* x) .* sin.(ky .* y))
    start = packet2d(g; x = (1.2, -2, 1.5), y = (1.5, 0.5, -1), m, hbar)
    free = qm.step(qm.Evolve2D.split_step(g, zeros(size(g)), 0.02; m, hbar), start, 60)
    got = qm.step(qm.Evolve2D.split_step(g, zeros(size(g)), 0.02; m, hbar, A), cis.(chi) .* start, 60)
    @test near(got, cis.(chi) .* free, 2e-5)

    # Round a circle in a uniform field, and back.
    g = qm.Grid2D(n = 128, length = 32)
    B, m, v = 1.5, 1.2, 2.0
    A = (-B / 2 .* g.y' .* ones(128), B / 2 .* g.x .* ones(1, 128))
    start = packet2d(g; x = (0.8, 0, m * v), y = (0.8, 0, 0), m)
    psi = qm.step(qm.Evolve2D.split_step(g, zeros(size(g)), 0.01; m, A), start, 200)
    at, w = qm.moments(g, psi), B / m
    @test at.mean_x ≈ v / w * sin(2w) atol = 1e-4
    @test at.mean_y ≈ -v / w * (1 - cos(2w)) atol = 1e-4
    @test near(qm.step(qm.Evolve2D.split_step(g, zeros(size(g)), -0.01; m, A), psi, 200), start, 1e-11)

    # A shielded tube: one quantum of flux changes nothing, and half of one darkens the axis behind it.
    g = qm.Grid2D(n = 128, length = (32, 30))
    r, turn = hypot.(g.x, g.y'), mod2pi.(atan.(g.y', g.x)) .- π
    shield, mask = 60 ./ (1 .+ exp.((r .- 2) ./ 0.3)), qm.Evolve2D.absorbing_mask(g, 4)
    packet = packet2d(g; x = (1.2, -5, 3), y = (2.2, 0, 0))
    none, half, one_ = map((0, 0.5, 1)) do flux
        s = qm.Evolve2D.split_step(g, shield, 0.01; mask, A = qm.Evolve2D.flux_tube(g, flux, 0.6))
        abs2.(qm.step(s, cis.(flux .* turn) .* packet, 350))
    end
    @test near(one_, none, 4e-3 * maximum(none))
    behind = 3 .< g.x .< 9
    @test sum(half[behind, 65]) < 1e-3 * sum(none[behind, 65])

    g, zero_ = qm.Grid2D(n = 16, length = 8), zeros(16, 16)
    for bad in (() -> qm.Evolve2D.split_step(g, zeros(256), 0.1), () -> qm.Evolve2D.split_step(g, zero_, 0.1; m = 0),
                () -> qm.Evolve2D.split_step(qm.Grid2D(n = (12, 16), length = 8), zeros(12, 16), 0.1),
                () -> qm.Evolve2D.split_step(g, zero_, 0.1; A = (zero_,)), () -> qm.Evolve2D.split_step(g, zero_, 0.1; A = (zero_, zeros(8, 32))),
                () -> qm.step(qm.Evolve2D.split_step(g, zero_, 0.1), zero_, 0), () -> qm.Evolve2D.flux_tube(g, 1, 0),
                () -> qm.Evolve2D.absorbing_mask(g, 0), () -> qm.Grid2D(n = (16, 16, 16), length = 8))
        @test_throws ArgumentError bad()
    end
end

@testset "phase space" begin
    g, p, hbar = qm.PeriodicGrid(n = 128, length = 24, center = 0.5), range(-6, 6; length = 121), 1.2
    ho = qm.Wells.harmonic(; omega = 1, hbar)
    psi = qm.psi.(ho, 3, g.x .- 0.5)
    W = qm.PhaseSpace.wigner(psi, g, p; hbar)
    @test size(W) == (128, 121) && W[65, 61] ≈ -1 / (π * hbar)
    @test near(sum(W; dims = 2) .* step(p), psi .^ 2, 1e-6)
    @test sum(abs2, W) * step(p) * g.dx ≈ 1 / (2π * hbar) rtol = 1e-6
    c = qm.PhaseSpace.cat(1.5 - 0.6im; phase = 0.8, omega = 1.3, m = 0.7, hbar = 1.1)
    g, p = qm.PeriodicGrid(n = 256, length = 24), range(-6, 6; length = 61)
    b, xi = sqrt(2) * qm.amplitude(c), g.x ./ c.x0
    psi = @. exp(-(xi - real(b))^2 / 2 + 1im * imag(b) * xi) + exp(0.8im - (xi + real(b))^2 / 2 - 1im * imag(b) * xi)
    @test near(qm.wigner(c, g.x, p), qm.PhaseSpace.wigner(qm.normalize(g, psi), g, p; hbar = 1.1), 1e-10)
    c, x = qm.PhaseSpace.cat(2; kappa = 0.1), range(-9, 9; length = 181)
    for t in (0, 1, 30)                                          # losing energy
        W = qm.wigner(c, x, x, t)
        @test sum(W) * 0.01 ≈ 1 && near(sum(W; dims = 2) .* 0.1, qm.density.(c, x, t), 1e-9)
        @test 2π * sum(abs2, W) * 0.01 ≈ qm.purity(c, t)
        @test (sum(W .* (x .^ 2 .+ x' .^ 2)) * 0.01 - 1) / 2 ≈ qm.mean_n(c, t)
    end
    @test_throws ArgumentError qm.PhaseSpace.cat(0; phase = π)
    @test_throws ArgumentError qm.PhaseSpace.wigner(ones(256), g, [100.0])
end

@testset "hydrogen" begin
    h = qm.hydrogen()
    # High states, where the factorials alone are 0: the values are Wolfram's, from exact input, and mpmath gives the same.
    far(T, l) = qm.radial(qm.hydrogen(Z = T(1)), 100, l, T(10000))
    @test all(near(far(T, l) / value, 1, 200 * max(eps(T), eps())) for T in (Float32, Float64, BigFloat), (l, value) in
              ((0, -7.717727014223306e-7), (50, -6.372316331701358e-7), (99, 2.3747727337966815e-6)))
    @test qm.polar(h, 1000, 500, 0.99) ≈ qm.polar(qm.hydrogen(Z = big(1.0)), 1000, 500, 0.99) != 0
    @test all(qm.r_matrix(h, n, l, n, l) ≈ qm.mean_r(h, n, l) for (n, l) in ((100, 99), (200, 1), (400, 4), (400, 200)))
    @test qm.energy(h, 1) == -0.5 && h.a == 1 && qm.r_matrix(h, 8, 3, 8, 3) ≈ qm.mean_r(h, 8, 3)
    up, down = qm.position_matrix(h, (2, 1, 1), (1, 0, 0)), qm.position_matrix(h, (1, 0, 0), (2, 1, 1))
    @test all(up .≈ conj.(down)) && abs(up[1]) ≈ abs(up[2]) > 0 && qm.position_matrix(h, (3, 2, 0), (1, 0, 0)) == (0, 0, 0)
    axis = ((1:60) .- 0.5) .- 30
    space = [(x, y, z) for x in axis, y in axis, z in axis]
    states = [(2, 1, 1), (2, 1, 0), (2, 1, -1), (3, 2, 2), (3, 2, -1), (3, 1, 1)]
    values = [[qm.psi(h, s, at...) for at in space] for s in states]
    @test all(abs(sum(conj.(a) .* b) - (i == j)) < 2e-3 for (i, a) in enumerate(values), (j, b) in enumerate(values))
    @test abs(sum(conj.(values[1]) .* first.(space) .* values[4]) - qm.position_matrix(h, states[1], states[4])[1]) < 3e-3
    d, at = 1e-3, (0.9, -1.4, 1.1)
    for s in ((1, 0, 0), (3, 1, -1), (4, 2, 1))                  # Hψ = Eψ by finite differences
        f(shift) = qm.psi(h, s, (at .+ shift)...)
        bend = sum(f(d .* e) + f(-d .* e) - 2 * f((0, 0, 0)) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))) / d^2
        @test abs(-bend / 2 - f((0, 0, 0)) / hypot(at...) - qm.energy(h, s[1]) * f((0, 0, 0))) < 1e-6
    end
    @test_throws ArgumentError qm.radial(h, 2, 2, 1)
    @test_throws ArgumentError qm.psi(h, (1, 0, 1), 0, 0, 0)
end

@testset "spins and measurements" begin
    q = qm.Qubit
    for (omega, delta, phase, t) in ((0.1, -5, 6, 4), (2.3, 1.1, 0.4, 3.3), (5, 0, 2, 0.7))
        v = q.rotate((0, 0, 1); omega, delta, phase, t)
        @test hypot(v...) ≈ 1 atol = 1e-12
        @test q.p1(v) ≈ q.rabi(; omega, delta, t) atol = 1e-12
        half = (; omega, delta, phase = 0, t = π / 2omega)
        v = q.rotate(q.rotate(q.rotate((0, 0, 1); half...); omega = 0, delta, phase = 0, t); half...)
        @test q.p1(v) ≈ q.ramsey(; omega, delta, wait = t) atol = 1e-11
    end
    @test all(q.bloch(1, 1im) .≈ (0, 1, 0))
    @test near(collect(q.rotate((0, 0, 1); omega = 1, delta = 0, phase = 0, t = π / 2)), [0, -1, 0], 1e-15)
    b, settings = qm.Bell, ((0, π / 4), (0, 3π / 4), (π / 2, π / 4), (π / 2, 3π / 4))
    @test b.chsh([b.correlation(s...) for s in settings]) ≈ 2sqrt(2) && b.chsh([b.local_correlation(s...) for s in settings]) ≈ 2
    @test b.estimate([[0, 0, 0, 0] for _ in 1:4]).sigma_S ≈ 2 / sqrt(3) && sum(b.probabilities(0.4, 1, 0.7)) ≈ 1
    s, x = qm.Eraser.slits(separation = 0.4, width = 0.1, wavelength = 8.1e-4, distance = 1000), range(-40, 40; length = 801)
    p = qm.joint.(s, x; theta = 1.1, phase = 0.6, coherence = 0.7)
    @test near(first.(p) .+ last.(p), qm.total.(s, x), 1e-14)
    @test qm.Eraser.visibility(1.1)^2 + qm.Eraser.distinguishability(1.1)^2 ≈ 1
    for (kind, plane) in Iterators.product((:entangled, :classical, :thermal), (:position, :momentum))
        s = getproperty(qm.Ghost, kind)(delta = 0.4, spread = 0.8)
        unit, reach = sqrt(qm.parts(s, plane)[1].var), 9 * sqrt(maximum(p -> p.var, qm.parts(s, plane)))
        x, far = range(-reach, reach; length = 401), 9reach
        cell, holes = step(x)^2, [unit .* r for r in ([-0.8, -0.2, -1.1, 0.9], [0.1, 1, -0.3, 0.4])]
        @test sum(qm.beam(s, plane, x, x)) * cell ≈ 1 && sum(qm.image(s, plane, holes, x, x)) * cell ≈ qm.click(s, plane, holes)
        rest = [[-far, -0.8, -far, far], [0.5, far, -far, far], [-0.8, 0.5, -far, -1], [-0.8, 0.5, 0.3, far]]
        @test qm.image(s, plane, [[-0.8, 0.5, -1, 0.3]], x, x) + qm.image(s, plane, rest, x, x) ≈ qm.beam(s, plane, x, x)
    end
    @test qm.Ghost.entangled(delta = 0.3, spread = 1).product ≈ 0.15 && qm.Ghost.classical(delta = 0.3, spread = 1).product ≈ 1
    for bad in (() -> q.bloch(0, 0), () -> b.correlation(0, 1, 1.5), () -> b.estimate([[1, 2, 3, -4] for _ in 1:4]), () -> b.chsh([1, 2]),
                () -> qm.Eraser.slits(separation = 1, width = 1.5), () -> qm.Ghost.classical(delta = 2.1, spread = 1),
                () -> qm.parts(qm.Ghost.thermal(delta = 1, spread = 1), :time), () -> qm.click(qm.Ghost.thermal(delta = 1, spread = 1), :position, [[1, 0, 0, 1]]))
        @test_throws ArgumentError bad()
    end
end

@testset "paths, beam splitters and frames" begin
    k = qm.Paths.kinked(t1 = 0.8, t2 = 1.7, m = 1.2, hbar = 0.4)
    a, b = 0.3, -0.9
    whole, at = qm.kernel(k.whole, a, b), qm.straight(k, a, b)
    @test qm.opening(k, a, b, -Inf, Inf) ≈ whole rtol = 1e-13
    @test qm.opening(k, a, b, -2, 0.1) + qm.opening(k, a, b, 0.1, 3) ≈ qm.opening(k, a, b, -2, 3)
    y = range(-1, 1.4; length = 20001)
    @test sum(qm.arrow.(k, a, y, b)[1:end-1] .+ qm.arrow.(k, a, y, b)[2:end]) * step(y) / 2 ≈ qm.opening(k, a, b, -1, 1.4) rtol = 1e-6
    @test qm.action(k, a, at + k.zone, b) ≈ qm.action(k.whole, a, b) + π * 0.4
    omega, T, t = 1.3, 0.9, range(0, 0.9; length = 2001)          # a spring's path, whose action is known
    x = @. (0.5 * sin(omega * (T - t)) - 0.8 * sin(omega * t)) / sin(omega * T)
    @test qm.Paths.action(x, step(t); V = omega^2 .* x .^ 2 ./ 2) ≈ omega / (2 * sin(omega * T)) * (0.89 * cos(omega * T) + 0.8) rtol = 1e-6
    for overlap in (0, 0.3, 1), reflectivity in (0, 0.2, 0.5), statistics in (:bosons, :fermions)
        @test sum(qm.Hom.probabilities(overlap; reflectivity, statistics)) ≈ 1
    end
    @test qm.Hom.probabilities(1).coincidence == 0 && qm.Hom.probabilities(1; statistics = :fermions).coincidence == 1
    psi = randn(Random.Xoshiro(2), ComplexF64, 32, 32)
    jump = qm.Frames.change
    @test jump(jump(jump(psi))) == psi && sum(abs2, jump(psi)) ≈ sum(abs2, psi)
    g = qm.Grid2D(n = 128, length = 16)
    lump(at) = qm.psi.(qm.Packets.free_gaussian(sigma0 = 0.3, x0 = at), g.x)
    psi = qm.product(g, lump(-2) + lump(2), lump(1))
    @test qm.Frames.purity(psi) ≈ 1 && qm.Frames.purity(jump(psi)) < 0.5
    for bad in (() -> qm.opening(k, a, b, 1, 1), () -> qm.Paths.action([1.0], 0.1), () -> qm.Paths.mean_arrow(-1, 1), () -> jump(ones(3, 3)),
                () -> qm.Hom.probabilities(1; statistics = :anyons), () -> qm.Hom.overlap(0; sigma = 1, purity = 1.2))
        @test_throws ArgumentError bad()
    end
end

@testset "a lattice" begin
    free, l = qm.Lattice.optical(depth = 0), qm.Lattice.optical(depth = 12, d = 1.3, m = 0.8, hbar = 1.1)
    @test near(qm.energy.(free, -3:0.5:3), (-3:0.5:3) .^ 2 ./ 2, 1e-11) && free.gap < 1e-12
    g = qm.PeriodicGrid(n = 1024, length = 64 * 1.3)
    for band in (0, 1)
        slope = (qm.energy(l, 0.9 + 1e-5, band) - qm.energy(l, 0.9 - 1e-5, band)) / 2e-5
        @test qm.velocity(l, 0.9, band) ≈ slope / 1.1 rtol = 1e-7
        psi = qm.packet(l, g; x0 = 5.2, sigma = 3, k0 = 0.2, band)
        @test qm.norm(g, psi) ≈ 1 && qm.populations(l, psi, g)[band+1] ≈ 1
    end
    for d in (0.35, 0.7, 1.1, 1.7), cells in (2, 6, 10, 18)              # rounding must not take the lowest momentum of an even number of cells for +π/d
        edge, on = qm.Lattice.optical(; depth = 5π^2 / d^2, d), qm.PeriodicGrid(n = 32cells, length = cells * d)
        # So wide a packet has this momentum alone, and is a state of the lattice, with the energy of the band there.
        psi = qm.packet(edge, on; sigma = 3cells * d, k0 = π / d)
        moved = qm.from_k(on, qm.to_k(on, psi) .* on.k .^ 2 ./ 2) .+ qm.potential.(edge, on.x) .* psi
        @test qm.norm(on, moved .- qm.energy(edge, π / d) .* psi) < 1e-9 * edge.depth
    end
    l = qm.Lattice.optical(depth = π^2)                                # what tunnels in one swing, against Landau and Zener
    force, g = 0.3 * l.gap^2 / 4, qm.PeriodicGrid(n = 2048, length = 128)
    s = qm.Evolve1D.split_step(g, qm.potential.(l, g.x) .- force .* g.x, qm.bloch_period(l, force) / 1500)
    @test 1 - qm.populations(l, qm.step(s, qm.packet(l, g; sigma = 3), 1500), g; count = 1)[1] ≈ qm.zener(l, force) atol = 0.004
    for bad in (() -> qm.Lattice.optical(depth = -1), () -> qm.energy(l, 0, 13), () -> qm.zener(l, 0), () -> qm.packet(l, qm.PeriodicGrid(n = 64, length = 8.5)),
                () -> qm.packet(l, qm.DirichletGrid(n = 64, x_min = 0, x_max = 8)))
        @test_throws ArgumentError bad()
    end
end

@testset "quantum information" begin
    n, places = 256, [4, 78, 201]                                      # the whole register, one reflection after another
    s, psi = qm.Grover.search(n; marked = 3), fill(1 / 16, 256)
    for k in 0:s.best+3
        v = qm.amplitudes(s, k)
        @test abs(v.marked - psi[4]) < 1e-12 && abs(v.rest - psi[1]) < 1e-12
        psi[places] .*= -1
        psi .= 2 * sum(psi) / n .- psi
    end
    for steps in (0.2, 0.5, 0.8, 3.7)
        v = qm.amplitudes(s, steps)
        @test 3 * abs2(v.marked) + 253 * abs2(v.rest) ≈ 1
    end
    @test qm.success(s, s.best) > 0.98 && qm.classical(s, 256) == 1 && qm.Grover.search(1).best == 0
    r, shor = qm.Shor.register(period = 12, qubits = 9), qm.Shor
    comb = zeros(512)
    comb[6:12:end] .= 1 / sqrt(qm.teeth(r, 5))
    direct = [sum(comb[x+1] * cispi(2 * x * c / 512) for x in 0:511) / sqrt(512) for c in 0:511]
    @test near(direct, [qm.amplitude(r, c; offset = 5) for c in 0:511], 1e-12) && sum(qm.probabilities(r)) ≈ 1
    @test shor.order(7, 15) == 4 && shor.qubits(15) == 8 && shor.factors(7, 4, 15) == [3, 5] && shor.period(192, 8, 7, 15) == 4
    @test shor.convergents(427, 11, 21) == [(0, 1), (1, 4), (1, 5), (4, 19)] && isempty(shor.factors(7, 3, 15))
    design = qm.Ions.design(0.4; loops = 2)
    g = qm.Ions.gate(coupling = 0.4, detuning = design.detuning, nbar = 3)
    @test qm.fidelity(g, design.time) ≈ 1 && sum(qm.populations(g, 1.234)) ≈ 1 && abs(qm.displacement(g, design.time)) < 1e-12
    v = [0.36, 0.48, 0.8]
    arrows = qm.Teleport.arrows(v)
    @test all(qm.Teleport.fix(arrows[i+1, :], i) ≈ v for i in 0:3) && near(sum(arrows; dims = 1), 0, 1e-15) && qm.Teleport.fidelity(1 / 3) ≈ 2 / 3
    psi = [0.1 + 0.2im, 0.5, -0.3im, 0.2 + 0.4im, -0.3, 0.1, 0.2im, 0.35]
    @test qm.Teleport.register(qm.Teleport.register(psi, [3, 0, 2]), [3, 0, 2]) ≈ psi && near(sum(qm.Teleport.swap(0.9, 0.7); dims = 1), 0, 1e-15)
    mean = [sum(abs2(qm.Teleport.register(psi, [a, b, c])[i]) for a in 0:3, b in 0:3, c in 0:3) / 64 for i in 1:8]
    @test all(mean .≈ sum(abs2, psi) / 8) && qm.Teleport.intact(1, 12) == 1 && qm.Teleport.intact(0) == 1 / 4
    for bad in (() -> qm.Grover.search(3; marked = 4), () -> qm.amplitudes(s, -1), () -> shor.order(3, 15), () -> shor.register(period = 9, qubits = 3),
                () -> qm.amplitude(r, 0; teeth = 50), () -> qm.Ions.gate(coupling = 1, detuning = 0), () -> qm.Teleport.arrows([1, 1, 0]), () -> qm.Teleport.fix(v, 4), () -> qm.Teleport.intact(1, 0),
                () -> qm.Teleport.register(psi, [0, 4, 1]), () -> qm.Teleport.register(psi, [0, 1]), () -> qm.Teleport.register(psi, Int[]), () -> qm.Teleport.swap(1, 1.1))
        @test_throws ArgumentError bad()
    end
end

@testset "atoms" begin
    d = qm.Zeno.decay(rate = 1.3, width = 4, detuning = 0.7)
    @test qm.survival(d, 1e-4) ≈ 1 - (1e-4 / d.zeno_time)^2 rtol = 1e-10
    @test qm.watched_rate(d, 0.3) ≈ -log(qm.watched(d, 1.5, 5)) / 1.5
    even = qm.Zeno.decay(rate = 2, width = 4)                          # D = 0, where the closed form turns into a polynomial
    @test qm.amplitude(even, 0.9) ≈ exp(-1.8) * (1 + 1.8)
    @test qm.Zeno.driven(200) > 0.98
    @test qm.Zeno.population(1) ≈ 0 atol = 1e-15
    @test qm.Hbt.g2(0, 1) == 2 && qm.Hbt.g2(0, 1; statistics = :fermions) == 0 && qm.Hbt.filling(2, 1; axes = 3) ≈ 2 * (2π)^1.5
    for j in (1 / 2, 3, 40)
        r = qm.Spin.rotation(j, 0.7)
        @test r * qm.Spin.rotation(j, -1.1) ≈ qm.Spin.rotation(j, -0.4) && r' * r ≈ one(r)
        @test sum(qm.Spin.kernel(j)) ≈ 1
        n = Int(2j)
        @test qm.Spin.kernel(j, -1) ≈ [1; zeros(n)] && qm.Spin.kernel(j, 1) ≈ [(-1)^i * binomial(big(n + 1), i + 1) for i in 0:n]
    end
    one_axis, two_axes = [0 0 0; 0 0 0; 0 0 1], [0 0 0; 0 0 1; 0 1 0]
    start = qm.Spin.twisted(40, 0)
    @test qm.Spin.evolve(start, 0.1; twist = one_axis) ≈ qm.Spin.twisted(40, 0.1)
    seen, want = qm.Spin.squeezing(qm.Spin.twisted(40, 0.1)), qm.Spin.twist(40, 0.1)
    @test all(getproperty(seen, key) ≈ getproperty(want, key) for key in keys(want))
    @test qm.Spin.squeezing(qm.Spin.evolve(start, 0.04; twist = two_axes)).wineland < 0.1
    @test qm.Spin.moments([0, 0, 1, 0, 0]).spread ≈ [3 0 0; 0 3 0; 0 0 0] && qm.Spin.squeezing([1, 0, 0, 0, 1]).fisher ≈ 4
    for n in (2, 7, 200)
        psi, m, t = qm.Spin.twisted(n, 0.02), n / 2 .- (0:n), qm.Spin.twist(n, 0.02)
        raise = sqrt.(n / 2 * (n / 2 + 1) .- m[2:end] .* (m[2:end] .+ 1))
        @test sum(abs2, psi) ≈ 1 && real(sum(conj(psi[1:end-1]) .* raise .* psi[2:end])) ≈ n / 2 * t.mean
        @test t.wineland < 1 && t.least * t.most >= t.mean^2 - 1e-9
    end
    c = qm.Condensate.trap(atoms = 5000, axial = 0.4, radial = 1.1, a = 0.004, m = 0.9, hbar = 1.2)
    f = qm.fraction(c, 0.5)
    @test f ≈ 1 - 0.125 - π^2 / 6 / 1.2020569031595942 * c.eta * 0.25 * f^0.4
    x, y = range(-120, 120; length = 401), range(-90, 90; length = 401)
    for t in (0.5, 1.2), flight in (0, 2)
        seen = qm.column(c, x, y, t, flight)
        @test sum(seen.thermal .+ seen.core) * step(x) * step(y) ≈ 5000 rtol = 1e-3
    end
    ideal = qm.Condensate.trap(atoms = 5000, axial = 0.4, radial = 1.1)
    @test all(qm.scales(ideal, 3) .≈ (hypot(1, 1.2), hypot(1, 3.3))) && qm.fraction(ideal, 0.5) == 0.875
    @test qm.Condensate.polylog(2, 0.4999999) ≈ qm.Condensate.polylog(2, 0.5000001) rtol = 1e-6
    for bad in (() -> qm.Zeno.driven(0), () -> qm.Hbt.g2(1, 1; blur = -1), () -> qm.Spin.rotation(0.3, 1), () -> qm.Spin.kernel(1, 2), () -> qm.Spin.moments([0, 0]), () -> qm.Spin.evolve([1, 0], 1; twist = [0 1 0; 0 0 0; 0 0 0]),
                () -> qm.Spin.evolve([1, 0], 1e9; field = (1, 0, 0)), () -> qm.Spin.twist(1, 1), () -> qm.fraction(c, 0),
                () -> qm.scales(c, -1), () -> qm.Condensate.polylog(5, 0.5), () -> qm.Condensate.trap(atoms = 1, axial = 1, radial = 1, a = -1))
        @test_throws ArgumentError bad()
    end
end

@testset "a Fermi gas" begin
    slope(order, u) = (qm.Fermi.integral(order, u + 1e-4) - qm.Fermi.integral(order, u - 1e-4)) / 2e-4
    @test all(isapprox(slope(order + 1, u), qm.Fermi.integral(order, u); rtol = 1e-7) for order in (2, 3), u in (-3, -0.2, 0.4, 6))
    gas = qm.Fermi.trap(atoms = 1e5, axial = 0.25, radial = 1, m = 0.8, hbar = 1.3)
    @test qm.chemical(gas, 0) == gas.EF && qm.energy(gas, 0) == 0.75 * gas.EF
    @test qm.occupation.(gas, [0, gas.EF, 2 * gas.EF], 0) == [1, 0.5, 0]
    @test all(qm.energy(gas, t) > gas.EF * max(0.75, 3t) && qm.chemical(gas, t) < gas.EF for t in (0.05, 0.2, 0.5, 1, 4))
    for t in (0, 0.1, 1.2), flight in (0, 9)
        a, b = 9 .* qm.cloud(gas, t, flight)
        x, y = range(-a, a; length = 401), range(-b, b; length = 401)
        @test sum(qm.column(gas, x, y, t, flight)) * step(x) * step(y) ≈ 1e5 rtol = 1e-5
    end
    @test all(qm.edge(gas) .≈ sqrt(2 * gas.EF / 0.8) ./ (0.25, 1))
    for bad in (() -> qm.Fermi.trap(atoms = 0, axial = 1, radial = 1), () -> qm.chemical(gas, -1), () -> qm.energy(gas, Inf), () -> qm.edge(gas, -1), () -> qm.cloud(gas, 1, -1),
                () -> qm.column(gas, [0], [0], -1), () -> qm.Fermi.integral(1, 0), () -> qm.Fermi.integral(2, NaN))
        @test_throws ArgumentError bad()
    end
end

@testset "Bragg pulses" begin
    b = qm.Bragg
    for (order, rabi) in ((1, 0.05), (2, 0.3), (3, 0.8))               # a long weak pulse has two states
        w = b.effective_rabi(order, rabi)
        p, offsets = b.pulse(; order, rabi, width = π / w, shape = :square, step = 0.1), [0, 0.5, 1] .* w ./ 4order
        @test near(qm.transfer.(p, offsets), [b.two_level(order, rabi, p.width; offset) for offset in offsets], 0.02)
    end
    area, order = 1.7, 2                                                 # a short one is a phase grating: Bessel functions of its area
    m, psi = qm.amplitudes(b.pulse(; order, rabi = area / 1e-4, width = 1e-4, shape = :square, step = 1e-5))
    angles = ((1:4000) .- 0.5) .* π ./ 4000
    bessel(n) = sum(cos.(n .* angles .- area .* sin.(angles))) / 4000
    @test all(abs(abs2(c) - bessel(abs(k + order) ÷ 2)^2) < 1e-5 for (k, c) in zip(m, psi) if abs(k) < 9)
    # A cosine is two tones, and shifting a single one moves its resonance by a quarter of its rate and its phase into the state it reaches.
    rate, phase = 6.0, 0.7
    two = b.pulse(order = 1, rabi = 0.8, width = 5, tones = [(0.5, rate, phase), (0.5, -rate, -phase)])
    @test two.area ≈ b.pulse(order = 1, rabi = 0.8, width = 5).area && near(qm.drive(two, 0.3), qm.envelope(two, 0.3) * cos(rate * 0.3 + phase), 1e-14)
    plain, moved = b.pulse(order = 1, rabi = 0.4, width = 5), b.pulse(order = 1, rabi = 0.4, width = 5, tones = [(1, rate, phase)])
    @test near(qm.transfer(moved, rate / 4 + 0.05), qm.transfer(plain, 0.05), 1e-6)
    @test near(qm.transfer(two, rate / 4), qm.transfer(plain, 0), 0.02)
    for shape in (:sinc, :reburp)                                       # the area is that of the envelope
        weak = b.pulse(; order = 1, rabi = 1e-3, width = 3, shape, zeros = 2.3)
        ts = range(weak.start, weak.end, 4001)
        @test isapprox(weak.area, step(ts) * (sum(qm.envelope(weak, t) for t in ts) - (qm.envelope(weak, ts[1]) + qm.envelope(weak, ts[end])) / 2); rtol = 1e-5)
        @test qm.envelope(weak, 0) ≈ 1e-3
    end
    ladder = qm.amplitudes(b.pulse(order = 1, rabi = 0.15, width = 60, shape = :square, tones = [(1, 8i, 0) for i in 0:7]))
    @test sum(abs2, ladder.psi[ladder.orders .> 11]) > 0.05 && abs2(ladder.psi[end]) < 1e-12
    @test eltype(qm.amplitudes(b.pulse(order = 1, rabi = 1f0, width = 1f0, tones = [(1f0, 2f0, 0f0)]), 0f0).psi) <: Complex
    for wrong in ((; tones = []), (; tones = [(1, 0)]), (; tones = [(1, NaN, 0)]), (; zeros = 0), (; shape = :round))
        @test_throws ArgumentError b.pulse(; order = 1, rabi = 1, width = 1, wrong...)
    end
    p = b.pulse(order = 3, rabi = 15, width = 0.4)
    shares = abs2.(qm.amplitudes(p, 0.17).psi)
    @test sum(shares) ≈ 1 && qm.transfer(p, 0.17) ≈ qm.transfer(p, -0.17) && qm.envelope(p, 0) == 15 && qm.envelope(p, 9) == 0
    path = qm.trace(p, [-1, 0, p.end], 0.17)
    @test near(path.rows[3, :], shares, 1e-5) && near(sum(path.rows; dims = 2), 1, 1e-12)
    @test abs2.(qm.amplitudes(p, 0, p.start + 1e-12).psi) ≈ (qm.amplitudes(p).orders .== -3)         # a moment is no step at all
    one_(step) = qm.transfer(b.pulse(; order = 1, rabi = 6, width = 0.4, step), 0.1)
    @test 11 < abs(one_(0.08) - one_(0.005)) / abs(one_(0.04) - one_(0.005)) < 24       # fourth order
    @test qm.transfer(b.pulse(order = 1, rabi = 300, width = 0.1), 150) < 1e-9          # far off resonance nothing happens
    strong(step) = abs2.(qm.amplitudes(b.pulse(; order = 1, rabi = 1000, width = 0.03, step), 0.1).psi)
    @test near(strong(1.0), strong(0.01), 1e-3) && sum(strong(1.0)) ≈ 1
    m, psi = qm.amplitudes(b.pulse(order = 5, rabi = 38, width = 0.29))  # Müller, Chiow and Chu, at half of the width they print
    @test abs2(psi[findfirst(==(-5), m)]) ≈ 0.029 atol = 1e-3
    @test abs2(psi[findfirst(==(5), m)]) ≈ 0.94 atol = 7e-3
    for bad in (() -> b.pulse(order = 0, rabi = 1, width = 1), () -> b.pulse(order = 1, rabi = -1, width = 1), () -> b.pulse(order = 1, rabi = 1, width = 1, shape = :round),
                () -> qm.trace(p, [0, -1]), () -> qm.trace(p, [p.end + 2, p.end + 1]), () -> b.effective_rabi(0, 1))
        @test_throws ArgumentError bad()
    end
end

@testset "any kind of number" begin
    big_ = qm.T(qm.Scatter.barrier(V0 = big(6), a = big(1) / 2), big(9) / 2)
    @test big_ isa BigFloat && big_ ≈ qm.T(qm.Scatter.barrier(V0 = 6, a = 0.5), 4.5)
    @test qm.energy(qm.Wells.infinite(L = big(1)), 1) ≈ big(π)^2 / 2 rtol = 1e-70
    @test qm.psi(qm.Wells.harmonic(omega = 1.0f0), 2, 0.5f0) isa Float32
    d = qm.DirichletGrid(n = 99, x_min = 0, x_max = 1)
    @test qm.Solve1D.eigen(zeros(Float32, 99), d).energies ≈ qm.Solve1D.eigen(zeros(99), d).energies
    @test qm.Lattice.optical(depth = 1.0f0) isa qm.Lattice.Optical{Float32}
    @test qm.Lattice.optical(depth = 1.0f0).gap ≈ qm.Lattice.optical(depth = 1).gap rtol = 1e-5
    for (basis, coeffs, kind) in ((big(1), [1, 1], BigFloat), (1, big.([1, 1]), BigFloat), (1.0f0, [1, 1im], Float64), (1.0f0, Float32[1, 1], Float32))
        s = qm.superpose(qm.Wells.infinite(L = basis), coeffs)          # the wider of the two
        @test s.mean_energy isa kind && isapprox(s.mean_energy, 5π^2 / 4; rtol = 1e-5) && qm.psi(s, 0.3f0, 0.1f0) isa Complex
    end
    # What single precision goes in with, it comes out with.
    h, c, gate = qm.hydrogen(Z = 1.0f0), qm.Condensate.trap(atoms = 1f3, axial = 1.0f0, radial = 1.0f0, a = 0.01f0), qm.Ions.gate(coupling = 0.1f0, detuning = 0.4f0)
    for value in (qm.position_matrix(h, (2, 1, 0), (1, 0, 0))[3], qm.r_matrix(h, 2, 1, 1, 0), c.eta, qm.chemical(c, 0.5f0), qm.Bell.local_correlation(0.1f0, 0.4f0),
                  qm.Paths.mean_arrow(3, 0.2f0), qm.Hbt.filling(0.1f0, 1.0f0), qm.Ions.design(0.1f0).time, qm.fidelity(gate, 3.0f0), qm.amplitude(qm.Zeno.decay(rate = 0.3f0, width = 1.0f0), 2.0f0))
        @test real(typeof(value)) == Float32
    end
    # The wider of two kinds of number wins, on whichever side it comes in.
    s = qm.Scatter.piecewise(edges = [0, 0.5], V = [0, 6, 0])
    @test qm.solve(s, big(4.5)).T isa BigFloat
    @test qm.polar(qm.hydrogen(), 2, 1, big(1) / 3) ≈ -sqrt(15 / (8 * big(π))) * sqrt(big(8) / 9) / 3 rtol = 1e-70
    g = qm.PeriodicGrid(n = 32, length = 10)
    @test eltype(qm.PhaseSpace.wigner(big.(exp.(-g.x .^ 2)), g, [0.0, 1.0])) == BigFloat
    for (f, at) in ((E -> qm.solve(s, E).T, 4.5), (u -> qm.polar(qm.hydrogen(), 3, 1, u), 0.3), (x -> abs2(qm.psi(qm.hydrogen(), (3, 2, 1), x, 0.2, 0.3)), 1.1), (x -> qm.psi(qm.Wells.harmonic(omega = 1), 40, x), 3.0))
        @test ForwardDiff.derivative(f, at) ≈ (f(at + 1e-5) - f(at - 1e-5)) / 2e-5 rtol = 1e-6
    end
end

@testset "far ends and wrong shapes" begin
    @test qm.amplitude(qm.Zeno.decay(rate = 1e-12, width = 1), 1e12) ≈ exp(-0.5) rtol = 1e-11                    # a decay that lasts, without lost digits
    for (rate, width, detuning, interval, want) in ((0.5, 1, 0, 1e-3, 2.4991669790417188e-4), (1e-12, 1, 0, 1, 3.6787944117146191e-13), (1, 1, 5, 1e-7, 4.9999998333332373e-8),
                                                    (1e-9, 2, -3000, 1e-3, 4.4218312328891555e-13), (1, 1, 0, 1e-10, 4.9999999998333335e-11))
        d = qm.Zeno.decay(; rate, width, detuning)                                                               # looks so close that a survival rounds to 1
        @test qm.watched_rate(d, interval) ≈ want rtol = 1e-11
        @test qm.watched(d, 1e9 * interval, 10^9) ≈ exp(-1e9 * interval * want) rtol = 1e-10
    end
    fast = qm.Zeno.decay(rate = 2.0^105, width = 1)                                                                # it swings many times before it decays
    @test qm.survival(fast, 1) ≈ exp(-1) * cos(2.0^52)^2 rtol = 1e-9
    @test qm.watched(fast, 1, 1) ≈ qm.survival(fast, 1) rtol = 1e-9
    @test all(abs(imag(qm.amplitude(qm.Zeno.decay(; rate, width = 1), t))) < 1e-15 for rate in (0.6, 7, 1e6, 2.0^104), t in (0.1, 1, 2.7))    # and is real with no detuning
    fine = qm.Zeno.decay(rate = big(1) / 3, width = 1)
    @test isapprox(qm.watched_rate(fine, big(10.0)^-30), big(10.0)^-30 / 6; rtol = 1e-29)
    @test qm.watched_rate(qm.Zeno.decay(rate = 1.0f-6, width = 1.0f0), 1.0f0) isa Float32
    rate_at(t) = qm.watched_rate(qm.Zeno.decay(rate = 1.3, width = 4, detuning = 0.7), t)
    @test ForwardDiff.derivative(rate_at, 0.2) ≈ (rate_at(0.2 + 1e-5) - rate_at(0.2 - 1e-5)) / 2e-5 rtol = 1e-6
    narrow, wide = qm.Zeno.decay(rate = 0.6, width = 1), qm.Zeno.decay(rate = big(6) / 10, width = 1)
    @test all(t -> isapprox(qm.amplitude(narrow, t), qm.amplitude(wide, t); rtol = 1e-13), (0, 1e-6, 0.01, 1, 2, 5, 30))
    @test qm.Shor.convergents(3, Int8(20), 15) == qm.Shor.convergents(3, 20, 15)
    h, pair = qm.hydrogen(), qm.Ghost.entangled(delta = 1, spread = 1)
    for bad in (() -> qm.psi(qm.Wells.infinite(L = 1), 0, -1.0), () -> qm.r_matrix(h, 0, 0, 0, 0), () -> qm.psi(h, (2, 1), 0.1, 0.2, 0.3), () -> qm.position_matrix(h, (2, 1), (1, 0, 0)),
                () -> qm.joint(pair, :position, (0, 0, 1), (0, 0)), () -> qm.Qubit.rotate((0, 0, 1, 0); omega = 1, delta = 0, phase = 0, t = 1))
        @test_throws ArgumentError bad()
    end
end

@testset "small matrices and density matrices" begin
    rng = Random.Xoshiro(5)
    some(n) = randn(rng, ComplexF64, n, n)
    for n in (1, 2, 7, 60)
        a = some(n)
        H = a + a'
        for M in (H, real(H))
            values, vectors = qm.Matrix.eigh(M)
            @test issorted(values) && near(vectors'vectors, one(H), 1e-12) && near(M * vectors, vectors .* values', 1e-11)
            @test all(v -> (x = v[findfirst(>((1 - 1e-6) * maximum(abs, v)), abs.(v))]; real(x) > 0 && abs(imag(x)) < 1e-14), eachcol(vectors))
        end
    end
    x, y, z = [0 1; 1 0], [0 -im; im 0], [1 0; 0 -1]
    @test qm.Matrix.eigh(sum(s -> qm.Matrix.kron(s, s), (x, y, z))).values ≈ [-3, 1, 1, 1]
    @test abs2(qm.Matrix.evolve([0.3 0.55; 0.55 -0.3], [1, 0], 2)[2]) ≈ qm.Qubit.rabi(omega = 1.1, delta = 0.6, t = 2)
    @test qm.Matrix.evolve(x, [1, 0], [0, π]; hbar = 2)[2] ≈ [0, -im]
    psi = some(5)[1:24]
    for keep in ([1], [3, 1], [1, 2, 3])
        @test near(qm.Density.reduce(psi, [2, 3, 4], keep), qm.Density.partial_trace(qm.Density.pure(psi), [2, 3, 4], keep), 1e-13)
    end
    A = some(3)
    @test qm.Density.expect(qm.Density.reduce(psi, [2, 3, 4], 2), A) ≈ qm.Density.expect(psi, kron([1 0; 0 1], A, qm.Density.pure([1, 0, 0, 0]) + qm.Density.pure([0, 1, 0, 0]) + qm.Density.pure([0, 0, 1, 0]) + qm.Density.pure([0, 0, 0, 1])))
    @test qm.Density.entropy(qm.Density.reduce([2, 1, 1, 2], [2, 2], 1)) ≈ 0.4689955935892812 && qm.Density.concurrence([2, 1, 1, 2]) ≈ 0.6
    @test qm.Density.purity(qm.Density.reduce(BigFloat[2, 1, 1, 2], [2, 2], 1)) ≈ big(82) / 100
    for bad in (() -> qm.Matrix.eigh([0 1; 0 0]), () -> qm.Matrix.eigh([1 2 3]), () -> qm.Matrix.eigh([NaN;;]), () -> qm.Matrix.evolve(x, [0, 0], 1), () -> qm.Density.reduce(psi, [2, 3], 1),
                () -> qm.Density.reduce(psi, [2, 3, 4], [1, 1]), () -> qm.Density.reduce(psi, [2, 3, 4], 0), () -> qm.Density.purity(zeros(2, 2)), () -> qm.Density.entropy(x; base = 1),
                () -> qm.Density.concurrence([1, 0]))
        @test_throws ArgumentError bad()
    end
end

@testset "loss, heat and single runs" begin
    rng, lower, none = Random.Xoshiro(6), qm.Fock.lower(2), zeros(2, 2)
    L = qm.Lindblad
    @test L.evolve(none, [lower], [1, 1] / sqrt(2), [1])[1] ≈ [1-exp(-1)/2 exp(-0.5)/2; exp(-0.5)/2 exp(-1)/2]
    @test L.steady(none, [sqrt(1.5) * lower, sqrt(0.5) * lower']) ≈ [0.75 0; 0 0.25]
    for (omega, delta) in ((1, 0), (1, 1), (3, 0))
        H = [delta omega; omega -delta] / 2
        still = L.steady(H, [lower])
        @test real(still[2, 2]) ≈ omega^2 / 4 / (delta^2 + 1 / 4 + omega^2 / 2)
        @test near(L.evolve(H, [lower], [1, 0], [60.0])[1], still, 1e-10)
    end
    a = randn(rng, ComplexF64, 5, 5)
    H, jumps, psi = a + a', [randn(rng, 5, 5) / 2, a / 3], a[:, 1] / sqrt(sum(abs2, a[:, 1]))
    early, late = L.evolve(H, jumps, psi, [0.5, 1.5]; hbar = 1.3)
    @test sum(late[i, i] for i in 1:5) ≈ 1 && near(late, late', 1e-13)
    @test near(qm.step(L.stepper(H, jumps, 0.25; hbar = 1.3), early, 4), late, 1e-12)
    @test near(L.evolve(H, jumps, L.steady(H, jumps), [1])[1], L.steady(H, jumps), 1e-11)
    cat = qm.Fock.coherent(1.5, 30).psi + qm.Fock.coherent(-1.5, 30).psi
    rho, closed = L.evolve(zeros(30, 30), [qm.Fock.lower(30)], cat / sqrt(sum(abs2, cat)), [0.5])[1], qm.PhaseSpace.cat(1.5; kappa = 1)
    @test qm.Density.purity(rho) ≈ qm.purity(closed, 0.5) && sum(n * real(rho[n+1, n+1]) for n in 0:29) ≈ qm.mean_n(closed, 0.5)
    exact = L.evolve(big.(none), [big.(lower)], BigFloat[0, 1], [big(1)])[1]
    @test abs(exact[2, 2] - exp(-big(1))) < 1e-70
    for (H, jumps) in ((none, [[1 0; 0 -1]]), ([0 1; 1 0], Base.Matrix{Float64}[]), (none, Base.Matrix{Float64}[]), (zeros(4, 4), [kron(lower, [1 0; 0 1])]),
            (kron([0 1; 1 0], [0 1; 1 0]), [0.3kron([1 0; 0 -1], [1 0; 0 1]), 0.4kron([1 0; 0 1], [1 0; 0 -1])]),
            (none, [[cos(1) (1-√2)/(1+√2); (1-√2)/(1+√2) -cos(1)]]))    # an axis where both starts have the same populations
        @test_throws "more than one" L.steady(H, jumps)
    end
    falls = [sqrt(k == 10 ? 1 : 1e-9) * [i == 1 && j == k for i in 1:10, j in 1:10] for k in 2:10]    # slow rates are no steady states
    @test L.steady(zeros(10, 10), falls)[1, 1] ≈ 1 atol = 1e-6
    run(draws, times) = (all = Iterators.Stateful(draws); L.trajectory(none, [lower], [1, 1], times, () -> popfirst!(all)))
    @test isempty(run([0.6], [1]).clicks) && abs2(run([0.6], [1]).states[1][2]) ≈ 1 / (1 + ℯ)
    out = run([0.7, 0.4, 0], [0.5, 1])
    @test only(out.clicks).jump == 1 && only(out.clicks).t ≈ -log(0.4) && abs(out.states[2][1]) ≈ 1
    out = L.trajectory(none, [lower], [0, 1], [700, 5000], () -> 0.0)  # with 0 drawn there is no click, however little is left of the norm
    @test isempty(out.clicks) && all(psi -> abs(psi[2]) ≈ 1, out.states)
    H, jumps = [0.5 0.5; 0.5 -0.5], [lower, 0.6 * lower']
    mean = sum(qm.Density.pure(L.trajectory(H, jumps, [1, 0], [2], () -> rand(rng)).states[1]) for _ in 1:2000) / 2000
    @test near(mean, L.evolve(H, jumps, [1, 0], [2])[1], 0.045)
    for bad in (() -> run([1], [1]), () -> L.evolve(none, [], [1, 0], [2, 1]), () -> L.evolve(none, [zeros(3, 3)], [1, 0], [1]), () -> L.stepper(none, [], 0), () -> qm.step(L.stepper(none, [], 1), [1, 0], -1),
                () -> L.evolve(none, [fill(1e200, 2, 2)], [1, 0], [1]))
        @test_throws ArgumentError bad()
    end
end

@testset "watched all the time and steered" begin
    rng, L = Random.Xoshiro(9), qm.Lindblad
    some(size = 1.0) = size * randn(rng, ComplexF64, 4, 4)
    A, K, F, B = some(), some(0.3), some(), some()
    H, F = A + A', F + F'
    rho = B * B' / real(sum(abs2, B))
    far = [0, sqrt(5 - √10), -sqrt(5 - √10), sqrt(5 + √10), -sqrt(5 + √10)]
    share = [8 / 15, (7 + 2√10) / 60, (7 + 2√10) / 60, (7 - 2√10) / 60, (7 - 2√10) / 60]    # Gauss and Hermite's rule: every noise there can be
    off = map((0.08, 0.04)) do dt
        watch = L.monitor(H, [K], dt; efficiency = 0.7, drives = [F])
        maximum(abs, sum(w * qm.step(watch, rho, xi, 0.6).state for (w, xi) in zip(share, far)) - L.evolve(H + 0.6F, [K], rho, [dt])[1])
    end
    @test off[2] < 1e-3 && off[1] / off[2] > 5
    watch = L.monitor(H, [K, F / 3], 0.05)
    out = qm.step(watch, [1, 0, 2im, 0], [0.4, -1.1])
    @test out.state isa Vector && sum(abs2, out.state) ≈ 1 && near(qm.follow(watch, [1, 0, 2im, 0], out.record), out.state, 1e-13)
    @test near(qm.step(watch, qm.Density.pure([1, 0, 2im, 0]), [0.4, -1.1]).state, qm.Density.pure(out.state), 1e-12)
    for (jumps, kept) in (([K, F], [0, 0]), (Matrix{ComplexF64}[], 1.0))    # with nobody watching, or nothing to watch
        quiet = qm.step(L.monitor(H, jumps, 0.05; efficiency = kept), rho, zeros(length(jumps)) .+ 0.3)
        @test all(iszero, quiet.record) && near(quiet.state, L.evolve(H, jumps, rho, [0.05])[1], 1e-12)
    end
    # A large part of a jump that tells nothing moves the record alone, however far the likelihoods go.
    for start in ([1.0, 0], [0.7 0.1; 0.1 0.3]), by in (0.0, 1.0)
        plain, moved = (L.monitor(zeros(2, 2), [[c by; by c]], 1) for c in (0, 20))
        a, b = qm.step(plain, start, [0.3]), qm.step(moved, start, [0.3])
        @test abs(b.record[1] - a.record[1] - 40) < 1e-11
        @test near(b.state, a.state, 1e-9) && near(qm.follow(moved, start, b.record), a.state, 1e-9)
    end
    @test_throws ArgumentError qm.step(L.monitor(zeros(2, 2), [[0 1e5; 1e5 0]], 1), [1, 0], 0)
    atom = qm.Feedback.oscillator(strength = 0.4, efficiency = 0.5, heating = 0.1, omega = 1.2, m = 0.8, hbar = 1.1)
    steps = qm.stepper(atom, 0.02)
    state = foldl((s, _) -> qm.step(steps, s, 0).state, 1:1500; init = qm.thermal(atom, 3))
    (; xx, pp, xp) = atom.variances
    @test state.xx ≈ xx rtol = 2e-3
    @test sqrt(xx * pp - xp^2) ≈ 1.1 / 2 / atom.purity
    @test atom.floor < qm.control(atom, 5).energy < qm.control(atom, 1).energy
    hold, start = qm.control(atom, 1), merge(state, (x = 1.0,))
    once = qm.step(steps, start, -0.8; force = qm.force(hold, start))
    @test all(values(qm.follow(steps, start, once.record; force = qm.force(hold, start))) .≈ values(once.state))
    @test qm.energy(atom, qm.thermal(atom, 2)) ≈ 2.5 * 1.1 * 1.2
    best = qm.Feedback.oscillator(strength = big(3) / 10)            # in any precision
    @test abs(best.variances.xx * best.variances.pp - best.variances.xp^2 - big(1) / 4) < 1e-70
    for bad in (() -> L.monitor(H, [K], 0), () -> L.monitor(H, [K], 1; efficiency = 2), () -> L.monitor(H, [K], 1; drives = [K]), () -> qm.step(watch, [1, 0, 0, 0], [1]), () -> qm.step(watch, [1, 0, 0, 0], [1, NaN]),
                () -> qm.Feedback.oscillator(strength = 0), () -> qm.Feedback.oscillator(strength = 1, efficiency = 0), () -> qm.stepper(atom, 0), () -> qm.control(atom, 0), () -> qm.control(atom, 1; stiffness = -2),
                () -> qm.thermal(atom, -1), () -> qm.energy(atom, merge(state, (xx = 0.01,))), () -> qm.step(steps, state, Inf))
        @test_throws ArgumentError bad()
    end
end

@testset "a free field" begin
    g = qm.PeriodicGrid(n = 256, length = 80)
    psi = qm.psi.(qm.Packets.free_gaussian(sigma0 = 3, x0 = -12, k0 = 2), g.x)
    weight = abs2.(qm.to_k(g, psi)) .* g.dk
    for (mass, c, hbar) in ((0, 1, 1), (0.6, 1.4, 0.7))
        f = qm.Field.scalar(mass; c, hbar)
        first, later = qm.ripple(f, psi, g), qm.ripple(f, psi, g, 9)
        moved = qm.evolve(f, first.phi, first.pi, g, 9)
        @test maximum(abs, moved.phi - later.phi) < 1e-11 && maximum(abs, moved.pi - later.pi) < 1e-11
        @test qm.quanta(f, later.phi, later.pi, g) ≈ weight
        all = sum(hbar .* qm.frequency.(f, g.k) .* weight)
        one = qm.particle(f, psi, g, 9)
        @test qm.integrate(g, qm.energy(f, later.phi, later.pi, g)) ≈ all && qm.integrate(g, one.energy) ≈ all
        speed = (qm.moments(g, one.psi).mean + 12) / 9
        @test speed ≈ sum(qm.velocity.(f, g.k) .* weight) rtol = 1e-7
        @test mass == 0 ? isapprox(speed, c; rtol = 1e-7) : speed < 0.98c
    end
    # A massless field has no particle at rest: that part of psi is left out.
    few = qm.PeriodicGrid(n = 8, length = 8)
    moving = cis.(2π .* few.x ./ 8) ./ sqrt(8)
    @test maximum(abs, qm.particle(qm.Field.scalar(), fill(sqrt(1 / 8), 8), few).psi) < 1e-15
    @test qm.particle(qm.Field.scalar(), 0.6 * fill(sqrt(1 / 8), 8) .+ 0.8 .* moving, few).psi ≈ 0.8 .* moving
    f, small = qm.Field.scalar(0.9; c = 1.1, hbar = 0.7), qm.PeriodicGrid(n = 16, length = 6, center = 1)
    C = qm.correlation(f, small)
    A = reduce(hcat, (qm.sample(f, [i == j for i in 1:16], small) for j in 1:16))
    @test A * A' ≈ [C[abs(i - j)+1] for i in 1:16, j in 1:16]
    @test qm.zero_point(f, small) ≈ 0.35 * sum(qm.frequency.(f, small.k))
    @test qm.velocity(qm.Field.scalar(), 0) == 0
    flat = zeros(16)
    for bad in (() -> qm.Field.scalar(-1), () -> qm.Field.scalar(NaN), () -> qm.Field.scalar(1; c = 0), () -> qm.evolve(f, flat, flat[1:7], small, 1), () -> qm.sample(f, zeros(9), small),
                () -> qm.correlation(f, qm.DirichletGrid(n = 16, x_min = 0, x_max = 1)))
        @test_throws ArgumentError bad()
    end
end

@testset "light that slows atoms and holds them" begin
    trap = qm.Cooling.trap(detuning = -1.3, saturation = 0.8, gradient = 0.6, waist = 7, k = 1.7)
    @test qm.force(trap, [1.1, -0.4, 0.7], [0.2, 0.5, -0.3]) ≈ -qm.force(trap, [-1.1, 0.4, -0.7], [-0.2, -0.5, 0.3])
    best = qm.Cooling.coldest(saturation = 0.8)
    @test qm.Cooling.trap(detuning = best.detuning, saturation = 0.8).kT ≈ best.kT
    @test qm.Cooling.trap(detuning = 0.9 * best.detuning, saturation = 0.8).kT > best.kT
    @test qm.Cooling.coldest().kT == 0.5 && qm.Cooling.trap(detuning = 0.7, saturation = 0.5).kT == Inf
    for bad in (() -> qm.Cooling.trap(detuning = -1, saturation = 0), () -> qm.Cooling.trap(detuning = NaN, saturation = 1), () -> qm.rates(trap, [0, 0], [0, 0, 0]),
                () -> qm.Cooling.coldest(saturation = -1))
        @test_throws ArgumentError bad()
    end
end

@testset "the beat of two distinct modes" begin
    beat = qm.Fock.beat_weight
    @test beat(0, 0, 0) == (weight = 0, intensity = 0.25, offset = 0.25)
    @test beat(2, 0, 0).weight == 1
    @test beat(0.5, 0.5, 0.5).weight == 1
    @test beat(0.5, 0.5, 0).weight == 0.5
    for n in (nextfloat(0.0), floatmax(Float64))
        @test beat(n, n, 0) == (weight = n, intensity = n + 0.25, offset = 0.25)
    end
    for args in ((0, 1, 1), (1, 0, 1), (1, 2, -1), (NaN, 1, 1), (1, 1, true), (1e308, 1e308, 1e308))
        @test_throws ArgumentError beat(args...)
    end
end

@testset "number states and a cavity" begin
    a = qm.Fock.lower(5)
    @test a * a' - a' * a ≈ [i == j ? (i == 5 ? -4 : 1) : 0 for i in 1:5, j in 1:5]
    @test qm.Fock.poisson(4, 4) ≈ 0.1953668148131647 && sum(qm.Fock.poisson.(100, 0:300)) ≈ 1
    light = qm.Fock.coherent(1 - 0.5im, 6)
    @test sum(abs2, light.psi) + light.lost ≈ 1 && qm.Density.expect(qm.Fock.coherent(1 - 0.5im, 30).psi, qm.Fock.lower(30)) ≈ 1 - 0.5im
    out = qm.Fock.beam_splitter([0, 0, 0, 0, 1, 0, 0, 0, 0], [3, 3]; theta = π / 4)
    pair = qm.Hom.probabilities(1)
    @test near(abs2.(out.psi[[7, 5, 3]]), [pair.first, pair.coincidence, pair.second], 1e-14) && out.lost == 0
    b, c = qm.Fock.modes([9, 9])
    mix = b' * c * cis(0.7)
    start = [q == 3 * 9 + 3 ? 0.6 : q == 9 + 5 ? 0.8 : 0.0 for q in 1:81]
    @test near(qm.Fock.beam_splitter(start, [9, 9]; theta = 0.6, phase = 0.7).psi, qm.Matrix.evolve(mix + mix', start, 0.6), 1e-13)
    small = qm.Fock.beam_splitter([0, 0, 0, 1], [2, 2]; theta = 0.6)
    @test small.lost + sum(abs2, small.psi) ≈ 1 && small.lost > 0.4
    f = qm.Fock.fermions(3)
    @test all(near(f[i] * f[j]' + f[j]' * f[i], (i == j) * one(f[1]), 1e-15) for i in 1:3, j in 1:3)
    atom = qm.Cavity.jaynes_cummings(g = 1)
    @test qm.excited.(atom, Ref(qm.Fock.coherent(4, 80).psi), [0.2, 8, 26]) ≈ [0.46721210653767, 0.5000004704416, 0.7779741122716]
    @test qm.levels(atom, 3) == (-2, 2) && qm.rabi(qm.Cavity.jaynes_cummings(g = 1, delta = 3), 3) == 5
    for bad in (() -> qm.Fock.lower(0), () -> qm.Fock.poisson(-1, 1), () -> qm.Fock.poisson(1, 0.5), () -> qm.Fock.coherent(1, 0), () -> qm.Fock.modes(Int[]), () -> qm.Fock.fermions(9),
                () -> qm.Fock.beam_splitter([1, 0], [2]; theta = 1), () -> qm.Cavity.jaynes_cummings(g = 0), () -> qm.levels(atom, -1))
        @test_throws ArgumentError bad()
    end
end

@testset "condensates on a line" begin
    g = qm.PeriodicGrid(n = 256, length = 24)
    V = g.x .^ 2 / 2
    for (strength, mu, energy, top) in ((0, 0.5, 0.5, 1 / sqrt(π)), (1, 0.86994381, 0.68948703, 0.50274868), (10, 3.10724309, 1.94712722, 0.30176567), (100, 14.13428709, 8.50852676, 0.14116532))
        c = qm.Solve1D.condensate(V, g, strength)
        @test abs(c.mu - mu) < 1e-8 && abs(c.energy - energy) < 1e-8 && abs(c.psi[129]^2 - top) < 1e-8 && qm.norm(g, c.psi) ≈ 1
        @test abs(2c.kinetic - 2c.potential + c.interaction) < 1e-9 * c.energy
        @test near(abs.(qm.step(qm.Evolve1D.split_step(g, V, 0.002; g = strength), c.psi, 500)), abs.(c.psi), 2e-6)
    end
    two = qm.PeriodicGrid(n = 128, length = 16) # two deep wells far apart: with ever so little attraction the atoms are all in one
    right = sum(abs2, qm.Solve1D.condensate((two.x .^ 2 .- 9) .^ 2 ./ 2, two, -1e-5).psi[two.x .> 0]) * two.dx
    @test max(right, 1 - right) > 0.999
    @test abs(qm.Solve1D.condensate(zero(V), g, -4; m = 0.7, hbar = 1.3).mu + 0.7 * 16 / 8 / 1.3^2) < 1e-6 && qm.Solve1D.condensate(zero(V), g, 3).mu ≈ 1 / 8
    line = qm.PeriodicGrid(n = 512, length = 60)
    kept = qm.step(qm.Evolve1D.split_step(line, zeros(512), 0.002; g = -2), cis.(line.x) ./ cosh.(line.x .+ 5) / sqrt(2), 2000)
    @test near(abs.(kept), 1 ./ cosh.(line.x .+ 1) / sqrt(2), 1e-4)
    for bad in (() -> qm.Solve1D.condensate(V[2:end], g, 1), () -> qm.Solve1D.condensate(V, g, NaN), () -> qm.Solve1D.condensate(V, g, 1; m = 0), () -> qm.Evolve1D.split_step(g, V, 1; g = Inf))
        @test_throws ArgumentError bad()
    end
end

@testset "coupled levels" begin
    g = qm.PeriodicGrid(n = 64, length = 16)
    wave = qm.psi.(qm.Packets.free_gaussian(sigma0 = 1, x0 = -1, k0 = 1.2), g.x)
    V, E = g.x .^ 2 / 2, qm.Evolve1D
    @test near(only(qm.step(E.coupled(g, [[V]], 0.01; g = 2, m = 0.7, hbar = 1.3), [wave], 50)), qm.step(E.split_step(g, V, 0.01; g = 2, m = 0.7, hbar = 1.3), wave, 50), 1e-12)
    H = [0.4 0.3-0.2im; 0.3+0.2im -0.1]
    free, turned = qm.step(E.split_step(g, zeros(64), 0.02), wave, 40), qm.Matrix.evolve(H, [1, 0], 0.8)
    two = qm.step(E.coupled(g, [[0.4, 0.3 - 0.2im], [0.3 + 0.2im, fill(-0.1, 64)]], 0.02), [wave, zero(wave)], 40)
    @test all(near(two[i], turned[i] * free, 1e-12) for i in 1:2)

    J, w, field = qm.Spin.matrices(3 / 2), 1.7, 0.9
    @test near(J.x * J.y - J.y * J.x, im * J.z, 1e-14) && near(J.x^2 + J.y^2 + J.z^2, 15 / 4 * one(J.x), 1e-14)
    round(t) = field * (cos(w * t) * J.x + sin(w * t) * J.y) + 0.4 * J.z
    first, late = qm.Levels.evolve(round, [1, 0, 0, 0], [0, 6])
    @test first ≈ [1, 0, 0, 0] && near(late, cis.(-6w * [1.5, 0.5, -0.5, -1.5]) .* qm.Matrix.evolve(field * J.x + (0.4 - w) * J.z, [1, 0, 0, 0], 6), 1e-8)
    sweep = only(qm.Levels.evolve(t -> [t 0.5; 0.5 -t], [1, 0], [20]; start = -20))
    @test abs(abs2(sweep[1]) - 0.4785264192) < 1e-8 && sum(abs2, sweep) ≈ 1

    # A clock may count from 1970. The steps are then shorter than what it can tell apart, and still have to add up (issue 60).
    counted(H, left = Ref(50000)) = t -> (left[] -= 1) < 0 ? error("no end to the steps") : H(t)
    still, state, late = [0.3 0.4-0.5im; 0.4+0.5im -0.2], [0.6, 0.8im], 1.7e9
    for times in ([late, nextfloat(late)], [late + 1e-6], [late + 2e-5, late + 1e-3])
        @test all(near(got, qm.Matrix.evolve(still, state, t - late), 1e-14) for (got, t) in zip(qm.Levels.evolve(counted(t -> still), state, times; start = late), times))
    end
    @test near(only(qm.Levels.evolve(counted(t -> still), state, [late + 2]; start = late)), qm.Matrix.evolve(still, state, 2), 1e-12)
    # A field that goes round fast, for which the steps have to be tried again: the same from 1000 on as from 0.
    fast(start, w = 1e5) = counted(t -> w * [0.2 0.45cis(-w * (t - start)); 0.45cis(w * (t - start)) -0.2])
    for (start, by) in ((1000.0, 1e-8), (late, 1e-3))
        @test near(only(qm.Levels.evolve(fast(start), [1, 0], [start + 1e-4]; start)), only(qm.Levels.evolve(fast(0), [1, 0], [start + 1e-4 - start])), by)
    end
    # Nor does a start long ago blur what is short now.
    begins = qm.Levels.evolve(counted(t -> [0 t>0; t>0 0]), [1, 0], [0, 1e-3, 1]; start = -1e16)
    @test all(near(got, [cos(t), -im * sin(t)], 1e-14) for (got, t) in zip(begins, (0, 1e-3, 1)))
    @test_throws ArgumentError qm.Levels.evolve(counted(t -> still), state, [2]; start = 1, step = 1e-17)

    for (off, now) in ((0, [1, -1]), (1e-6, [-1, 1]))
        @test near(qm.Levels.follow(x -> [x off; off -x], [-1, -0.3, 0.4, 1]).values[4], now, 1e-9)
    end
    jump = qm.Levels.follow(x -> x <= 0 ? [0 0; 0 1] : [0.5 0.5; 0.5 0.5], [-1, 0, 1]).values    # it jumps at 0, where numbers can get as close as they like
    @test all(v -> near(sort(v), [0, 1], 1e-12), jump)
    @test near(qm.Levels.follow(x -> [x 0.1; 0.1 -x], [-1, 1, 1e16]).values[2], [-hypot(1, 0.1), hypot(1, 0.1)], 1e-12)
    for far in (1e14, 1e16, 1e300)                                       # nor is a wide step a reason to look less closely
        @test near(qm.Levels.follow(x -> [tanh(x) 0.1; 0.1 -tanh(x)], [-1, far]).values[2], [-hypot(1, 0.1), hypot(1, 0.1)], 1e-12)
    end
    turn = qm.Levels.follow(a -> [cos(a) sin(a); sin(a) -cos(a)], range(0, 2π, length = 9)).vectors
    @test near(turn[9], -turn[1], 1e-12)
    S = qm.Spin.matrices(2)
    x = -4:0.1:4
    kept = qm.Levels.follow(x -> (x^2 / 2 - 2) * S.z + S.x / 2, x).values
    @test all(near(kept[i], (-2:2) * hypot(x[i]^2 / 2 - 2, 0.5), 1e-12) for i in eachindex(x))
    for bad in (() -> E.coupled(g, [[0, 1], [2, 0]], 1), () -> E.coupled(g, [[0, 1]], 1), () -> E.coupled(g, [[[1, 2]]], 1), () -> qm.step(E.coupled(g, [[0]], 1), [wave, wave], 1),
                () -> qm.Spin.matrices(0.3), () -> qm.Levels.evolve(round, [1, 0], [1]), () -> qm.Levels.evolve(round, [1, 0, 0, 0], [1, 0]), () -> qm.Levels.evolve(round, [1, 0, 0, 0], [1]; step = 0),
                () -> qm.Levels.evolve(t -> [0 1; 0 0], [1, 0], [1]), () -> qm.Levels.follow(round, Float64[]), () -> qm.Levels.follow(round, [NaN]))
        @test_throws ArgumentError bad()
    end
end

@testset "bosons on a few sites" begin
    row = qm.Hubbard.chain(atoms = 2, sites = 2, U = 4)
    @test [collect(s) for s in row.states] == [[2, 0], [1, 1], [0, 2]] && qm.ground(row).energy ≈ 2 - sqrt(8)
    late, early = qm.evolve(row, [1, 0, 0], [1, 0.5])
    @test near(abs2.(early), [0.7140334, 0.2439204, 0.0420462], 1e-7) && near(abs2.(late), [0.7851304, 0.0237271, 0.1911426], 1e-7)
    @test near(qm.evolve(row, late, -1), [1, 0, 0], 1e-13)
    for (size, U, energy, spread, beside) in ((4, 0, -8, 0.75, 1), (4, 4, -3.97651301, 0.3381432, 0.83520732), (4, 20, -0.81831833, 0.02128913, 0.20873545), (5, 4, -4.82215149, 0.3437735, 0.82598865))
        chain = qm.Hubbard.chain(atoms = size, sites = size, U = U, ring = true)
        low, psi = qm.ground(chain)
        @test abs(low - energy) < 1e-8 && near(qm.variance(chain, psi), fill(spread, size), 1e-8) && abs(qm.coherence(chain, psi)[1, 2] - beside) < 1e-8
        @test qm.numbers(chain, psi) ≈ ones(size) && sum(qm.momentum(chain, psi, 2π * q / size) for q in 1:size) ≈ size
    end
    @test qm.Hubbard.lobe(sqrt(2) - 1) ≈ 3 - 2sqrt(2) && qm.Hubbard.lobe(1.5; filling = 2) ≈ 0.1 && qm.Hubbard.lobe(0.5; filling = 2) == 0
    @test qm.Hubbard.lobe(sqrt(big(2)) - 1) ≈ 3 - 2sqrt(big(2))
    for bad in (() -> qm.Hubbard.chain(atoms = 0, sites = 1), () -> qm.Hubbard.chain(atoms = 1, sites = 2, J = -1), () -> qm.Hubbard.chain(atoms = 1, sites = 2, U = NaN), () -> qm.Hubbard.chain(atoms = 9, sites = 9), () -> qm.Hubbard.chain(atoms = 1, sites = 201),
                () -> qm.numbers(row, [1, 0]), () -> qm.evolve(row, [0, 0, 0], 1), () -> qm.Hubbard.lobe(0.5; filling = 0))
        @test_throws ArgumentError bad()
    end
end

@testset "units by their labels, their constants and published numbers" begin
    u = qm.Units
    rb = u.recoil(m = 86.909180527, k = 2π / 0.780241209686, base = u.LAB_ATOM)
    for system in (u.SI, u.EV_NM_FS, u.ATOMIC, u.LAB_ATOM, u.relativistic("eV"), u.relativistic(:TeV), rb, u.scaled(m = 3, length = 0.7))
        system.name in ("recoil", "scaled") || for q in (:mass, :length, :time, :energy, :temperature)
            @test u.convert(1, q, system, system[q]) ≈ 1
        end
        for (field, q, unit) in ((:hbar, "action", "hbar"), (:h, "action", "h"), (:c, "velocity", "c"), (:m_e, "mass", "m_e"), (:m_u, "mass", "u"), (:k_B, (1, 2, -2, -1), "k_B"))
            @test u.convert(system[field], q, system, unit) ≈ 1
        end
    end
    @test isapprox(u.convert(1, "time", u.ATOMIC, "s"), 2.4188843265864e-17; rtol = 1e-13) && isapprox(u.convert(1, "length", u.relativistic("MeV"), "fm"), 197.3269804; rtol = 1e-9)
    @test isapprox(u.convert(1, "energy", rb, "h kHz"), 3.771; rtol = 1e-4) && u.convert([1, 2.5], "time", "s", "ms") ≈ [1000, 2500] && u.convert(1, "length", "µm", "nm") ≈ 1000
    c = u.convert
    for bad in (() -> c(1, "energy", u.NATURAL, "eV"), () -> u.scaled(m = 1, length = 1, base = u.NATURAL), () -> u.scaled(m = 0, length = 1), () -> u.recoil(m = 1, k = 1, base = "SI"), () -> u.relativistic("J"), () -> c(1, "length", "nm", "s"),
                () -> c(1, "length", "furlong", "m"), () -> c(1, "length", "", "m"), () -> c(1, "length", "m/", "m"), () -> c(1, "frequency", "1/s/s", "Hz"), () -> c(1, "length", "m^1.5", "m"), () -> c(1, "size", "m", "m"),
                () -> c(1, (1, 0), "kg", "g"), () -> c(1, (0, NaN, 0, 0), "m", "m"), () -> c(1, "length", "^2", "m"))
        @test_throws ArgumentError bad()
    end
end

@testset "errors through a calculation" begin
    p, covariance = qm.Uncertainty.propagate, qm.Uncertainty.covariance
    dice = Random.Xoshiro(1)
    random() = rand(dice)
    small = p(exp, 0, 0.05)
    @test small.method == :derivative && small.linear && abs(small.sigma - 0.05) < 1e-7 && 0.00216 < small.sigma_error < 0.00219
    s = 0.8
    large = p(exp, 0, s; random, samples = 20000)
    @test large.method == :sampling && !large.linear && abs(large.sigma - sqrt(exp(s^2) * expm1(s^2))) < 5 * large.sigma_error
    @test isapprox(large.low, exp(-s); rtol = 0.03) && isapprox(large.high, exp(s); rtol = 0.03)
    for (f, x, e) in ((x -> x^2, 0, 1), (*, [0, 0], [1, 1]), (x -> x > 0.5 ? 1 : 0, 0, 1))
        @test p(f, x, e; random).method == :sampling && !p(f, x, e; method = :derivative).linear
    end
    @test p(sqrt, 1, 0.6; method = "derivative").sigma_error == Inf
    cov = covariance([0.1, 0.2], [1 0.5; 0.5 1])
    both = p((x, y) -> [x + y, x - y], [1, 2], cov)
    @test both.covariance ≈ [0.07 -0.03; -0.03 0.03] && p((a, b) -> [(a + b) / 2, (a - b) / 2], both.value, both.covariance).covariance ≈ cov
    # An offset hides no error, and neither does a correlation that is almost perfect.
    lifted = p(x -> 1e14 + x^2, 0, 1; random)
    @test lifted.method == :sampling && !lifted.linear && isapprox(lifted.sigma, sqrt(2); rtol = 0.2)
    @test isapprox(p(identity, 1e15, 1).sigma, 1; rtol = 1e-3) && p(x -> sin(x)^2 + cos(x)^2, 1, 0.3).method == :derivative
    @test_throws ArgumentError p(identity, 1e16, 1)
    drawn(top) = p(x -> top + x^2, 0, 1; method = :sampling, samples = 20000, random = () -> 0.5).sigma
    @test isapprox(drawn(1e14), drawn(0); rtol = 0.01)
    @test p(x -> 1e14, 0, 1).method == :derivative && p(x -> 1e14, 0, 1).sigma == 0
    r = 1 - 1e-12
    @test isapprox(p(-, [0, 0], [1 r; r 1]; method = :derivative).sigma, sqrt(2 * (1 - r)); rtol = 1e-3) && p((x, y) -> x - 3y, [0, 0], [9 3; 3 1]).sigma < 1e-15
    one = p(x -> 2x, 1, 0.1; method = :sampling, random)
    @test one.linear === one.nonlinearity === one.contributions === nothing
    for bad in (() -> p(identity, 1, -1), () -> p(identity, 1, [1, 1]), () -> p(identity, Float64[], Float64[]), () -> p(identity, NaN, 1), () -> p(identity, 1, 1; method = :best), () -> p(identity, 1, 1; tolerance = -1), () -> p(identity, 1, 1; samples = 5),
                () -> p(x -> 1im, 1, 1), () -> p(x -> Float64[], 1, 1), () -> p(x -> NaN, 1, 1), () -> p(x -> x > 1 ? [1, 1] : [1], 1, 1), () -> p(+, [1, 1], [1 2; 2 1]), () -> p(+, [1, 1], [1 0.5; 0 1]), () -> p(identity, 1, 1; method = :sampling, random = () -> 1),
                () -> covariance([1, 1], [1 2; 2 1]), () -> covariance([1, 1], [1 0]), () -> covariance([1, -1], [1 0; 0 1]), () -> covariance([1, 1], [2 0; 0 1]))
        @test_throws ArgumentError bad()
    end
    @test_throws KeyError p(x -> Dict()[x], 1, 1)
end

@testset "textbook conventions" begin
    C = qm.Conventions
    g = qm.PeriodicGrid(n = 256, length = 40, center = 0.7)
    psi = qm.psi.(qm.Packets.free_gaussian(sigma0 = 1.3, x0 = 0.9, k0 = 1.5), g.x)
    for name in (:symmetric, :one_sided, :forward, :cycles, :momentum), sign in (-1, 1)
        F = C.fourier(; name, sign, hbar = 1.7)
        q, phi = qm.from_core(F, g.k, qm.to_k(g, psi))
        @test abs(phi[141] - F.factor * g.dx * sum(psi .* cis.(-F.scale * q[141] .* g.x))) < 1e-12
        @test sum(abs2, phi) * abs(q[2] - q[1]) * F.weight ≈ 1 && near(qm.to_core(F, q, phi).phi, qm.to_k(g, psi), 1e-14)
    end
    w = C.infinite_well(size = 1.6, layout = :centred)
    @test all(isapprox(qm.psi(w, n, 0.3), sqrt(2 / 1.6) * (isodd(n) ? cos : sin)(n * π * 0.3 / 1.6)) for n in 1:4)
    @test qm.mean_x(w, 2) == 0 && qm.x_matrix(w, 1, 2) > 0 && qm.psi(w, 1, 0.81) == 0
    @test qm.mean_x(qm.superpose(C.infinite_well(size = 1, layout = "centred"), [1, 1]), 0) ≈ 16 / 9π^2
    rim, bottom = (C.finite_well(; V0 = 30, size = 0.8, zero) for zero in (:rim, :bottom))
    @test qm.energy(bottom, 2) ≈ qm.energy(rim, 2) + 30 && qm.energy(rim, 2) == qm.energy(qm.Wells.finite(V0 = 30, a = 0.8), 2) && bottom.left == -0.8 && bottom.count == rim.count && rim.hbar == 1
    @test C.convert(C.convert(1.7, "decay", "half_life", "linewidth"), :decay, :linewidth, :half_life) ≈ 1.7 && C.convert.([1, 2], :size, :half_width, :width) == [2, 4]
    for bad in (() -> C.convert(1, :colour, :a, :b), () -> C.convert(1, :size, :radius, :width), () -> C.convert(0, :decay, :population, :lifetime), () -> C.fourier(name = :mine), () -> C.fourier(sign = 0), () -> C.fourier(hbar = 0), () -> C.fourier(factor = -1),
                () -> C.fourier(factor = NaN), () -> C.fourier(scale = 0), () -> C.infinite_well(size = 1, layout = :left), () -> C.infinite_well(size = 0), () -> C.finite_well(V0 = 1, size = 1, zero = :top), () -> qm.energy(rim, 99))
        @test_throws ArgumentError bad()
    end
end

@testset "vortex links need a single choice in both directions" begin
    link = qm.Fluid.link
    a = (x = 0, y = 0, sign = 1)
    b, c = merge(a, (x = 1,)), merge(a, (x = 1.25,))
    @test link([a, c], [b], 1) == (links = [], before = [1, 1], after = [2])
    @test link([b], [c, a], 1) == (links = [], before = [2], after = [1, 1])
    @test link([], [a], 1) == (links = [], before = [], after = [0])
    @test link([a], [merge(a, (sign = -1,)), c], 1).before == [0]
    @test link([a], [merge(b, (x = -9,))], 1; period = (10, 4)).links == [(i = 1, j = 1, dx = 1, dy = 0)]
    @test_throws ArgumentError link([], [], 1; period = (2, 4))
    @test_throws ArgumentError link([], [merge(a, (sign = 0,))], 1)
    @test_throws ArgumentError link([a], [], Inf)
end

@testset "available intervals determine the last observation time" begin
    next_gap = qm.Fluid.next_gap
    state = (gap = 0, short = 3, long = 2)
    t = 0
    for prefer in (true, false, true, true, true)
        state = next_gap(state.short, state.long, prefer)
        t += state.gap
        @test t + state.short + 2 * state.long == 7
    end
    @test t == 7
    @test next_gap(state.short, state.long, true) == (gap = 0, short = 0, long = 0)
    @test next_gap(typemax(UInt32), 0, true).short == 2^32 - 2
    for bad in (-1, 0.5, true, 2^32, "1")
        @test_throws ArgumentError next_gap(0, bad, true)
    end
    @test_throws ArgumentError next_gap(1, 1, 1)
end

@testset "vortices must be unique nearest candidates in both directions" begin
    nearest = qm.Fluid.nearest
    at(x) = (x = x, y = 0, sign = 1)
    a, b = [at(0)], [at(-1), at(1)]
    @test isempty(nearest(a, b, 1).links)
    @test isempty(nearest(b, a, 1).links)
    for method in (qm.Fluid.link, nearest)
        for scale in (1., 2.0^-600, 2.0^600), (points, reach) in
                (([(47, 28), (52, 17)], 60.), ([(7, 6), (9, 2)], sqrt(85.)))
            pair = [(x = x * scale, y = y * scale, sign = 1) for (x, y) in points]
            @test method(a, pair, reach * scale) == (links = [], before = [2], after = [1, 1])
            @test method(pair, a, reach * scale) == (links = [], before = [1, 1], after = [2])
        end
        point = [(x = 1, y = 5, sign = 1)]
        @test length(method(a, point, sqrt(26.)).links) == 1
        @test method(a, point, prevfloat(sqrt(26.))).before == [0]
    end
    pair = [(x = 1., y = 2.0^-26, sign = 1), at(1)]
    @test only(nearest(a, pair, 1).links).j == 2
    @test only(nearest(pair, a, 1).links).i == 2
    mixed = at.([2.0^600, 1., 2.0^-600])
    @test only(nearest(a, mixed, 2.0^600).links).j == 3
    @test only(nearest(mixed, a, 2.0^600).links).i == 3
    # A closer point across the seam breaks the tie.
    c = [b; at(9.5)]
    found = nearest(a, c, 1; period = (10, 4))
    @test found == (links = [(i = 1, j = 3, dx = -0.5, dy = 0)], before = [3], after = [1, 1, 1])
    @test nearest(c, a, 1; period = (10, 4)).links == [(i = 3, j = 1, dx = 0.5, dy = 0)]
    @test nearest(a, [], 1) == (links = [], before = [0], after = [])
    @test nearest(a, [at(1), merge(at(0), (sign = -1,))], 1).after == [1, 0]
    @test_throws ArgumentError nearest([], [], 1; period = (2, 4))
end

@testset "vortex worldlines" begin
    trace = qm.Fluid.worldlines
    stationary = repeat([0, π/2, -π/2, π], 3)
    path = [(0.5, 0.5, t) for t in 0:2]
    @test trace(stationary, [2, 2, 3]).paths == [path]
    @test trace(-stationary, (2, 2, 3)).paths == [reverse(path)]

    # A pair appears and disappears between two empty pictures.
    loop = [atan(y-0.5, (x-1)^2 + (t-1)^2 - 0.5) for t in 0:2 for y in 0:1 for x in 0:2]
    @test trace(loop, (3, 2, 3)).paths ==
        [[(0.5, 0.5, 1), (1, 0.5, 0.5), (1.5, 0.5, 1), (1, 0.5, 1.5), (0.5, 0.5, 1)]]
    # Conversely, losing the empty middle picture makes two pairs look like one persistent pair.
    pairs = [atan(y-0.5, (x-1)^2 + t*(2-t) - 0.5) for t in 0:2 for y in 0:1 for x in 0:2]
    @test [last.(p) for p in trace(pairs, (3, 2, 3)).paths] == [[0, 0.5, 0], [2, 1.5, 2]]
    @test [last.(p) for p in trace(pairs[[1:6; 13:18]], (3, 2, 2)).paths] == [[1, 0], [0, 1]]

    wave = [atan(sinpi((y-0.25)/2), sinpi((x-0.25+0.5t)/2)) for t in 0:1 for y in 0:3 for x in 0:3]
    seam = trace(wave, (4, 4, 2); periodic = true)
    @test length(seam.paths) == 4 && isempty(seam.ambiguous) && isempty(seam.masked)
    @test first(seam.paths) == [(0.5, 0.5, 0), (0, 0.5, 0.5), (3.5, 0.5, 1)]

    cube = (2, 2, 2)
    for p in ([π - 1e-13; zeros(7)], [0, 0, 0, 0, 2, -2, -2, 2])
        unresolved = trace(p, cube)
        @test isempty(unresolved.paths) && unresolved.ambiguous == [(0, 0, 0)]
    end
    missing_phase = trace([π; NaN; zeros(10)], (3, 2, 2))
    @test isempty(missing_phase.ambiguous) && missing_phase.masked == [(0, 0, 0), (1, 0, 0)]
    @test_throws ArgumentError trace(zeros(8), cube; periodic = true)
    @test_throws ArgumentError trace(zeros(8), (2, 2, 2.0))
    @test_throws ArgumentError trace(zeros(8), (1, 4, 2))
    @test_throws ArgumentError trace(zeros(7), cube)
    @test_throws ArgumentError trace(zeros(cube), cube)
    @test_throws ArgumentError trace([Inf; zeros(7)], cube)
    @test_throws ArgumentError trace([π + 0.1; zeros(7)], cube)
end

@testset "a flat quantum fluid" begin
    g = qm.Grid2D(n = 64, length = 64, center = (3, -5))
    gas = qm.Fluid.gas(g; g = 2, density = 0.5)
    V = qm.Fluid.box(g, 48, 5)
    rest = qm.settle(gas, sqrt.(max.(0.5 .* (1 .- V), 0)), V, 12)
    want = [(x = -7.3, y = 6.2, sign = 1), (x = 12.4, y = -14.6, sign = -1), (x = 18.0, y = 9.1, sign = -1)]
    inside = V .< 0.02
    start = qm.imprint(gas, rest, want, 48)
    found = sort(qm.vortices(gas, start; inside); by = v -> v.x)
    @test length(found) == 3 && all(v.sign == w.sign && hypot(v.x - w.x, v.y - w.y) < 0.1 for (v, w) in zip(found, want))
    @test qm.Fluid.likeness(want) ≈ 2 / 3 && qm.Fluid.likeness(want[1:1]) == 0.5
    # The loop takes energy out, and the vortices stay. A potential put in leaves the stepper it came from as it was.
    psi = qm.settle(gas, start, V, 3)
    first_, norm_ = qm.energy(gas, psi; V), qm.norm(g, psi)
    open_ = qm.Evolve2D.split_step(g, V, 0.25; g = 2)
    once, stepper, watch = qm.step(open_, psi, 2), open_, qm.Fluid.loop(gas, k -> 0.05 * exp(-(k / 0.75)^6), 0.5)
    begun = copy(psi)
    for _ in 1:60
        psi = qm.step(stepper, psi, 2)
        stepper = qm.potential(stepper, V .+ qm.look(watch, abs2.(psi)))
    end
    @test qm.energy(gas, psi; V) < first_ - 0.01 && length(qm.vortices(gas, psi; inside)) == 3 && qm.norm(g, psi) ≈ norm_
    @test qm.step(open_, begun, 2) == once

    rng = Random.Xoshiro(4)
    h = qm.Grid2D(n = (32, 64), length = (20, 30))
    ripple(a, b, by) = by .* cospi.(2 .* (a .* (0:31) ./ 32 .+ b .* (0:63)' ./ 64) .+ a .- b ./ 3)
    free = qm.Fluid.gas(h; g = 0.9, density = 1.2, m = 0.8, hbar = 1.1)
    for k in (0.1, 1, 10)
        mode = qm.bogoliubov(free, k)
        @test mode.u^2 - mode.v^2 ≈ 1
        @test (mode.u - mode.v)^2 ≈ mode.structure
        @test free.hbar * qm.frequency(free, k) * mode.structure ≈ (free.hbar * k)^2 / (2 * free.m)
    end
    for bad in (0, -1, NaN, Inf)
        @test_throws ArgumentError qm.bogoliubov(free, bad)
    end
    psi = 1.1 .+ ripple(1, 0, 0.1) .+ ripple(1, 2, 0.08) .+ im .* (ripple(0, 1, 0.1) .+ ripple(2, -1, 0.05))
    phase = cispi.(2 .* ((0:31) ./ 32 .- (0:63)' ./ 64))
    drift = qm.motion(free, phase)
    @test drift.vx ≈ 1.1 * 2π / (0.8 * 20) && drift.vy ≈ -1.1 * 2π / (0.8 * 30)
    @test drift.internal < 1e-24 && drift.bulk ≈ drift.kinetic
    @test qm.motion(free, psi .* phase).internal ≈ qm.motion(free, psi).internal
    @test_throws ArgumentError qm.motion(free, zero(psi))
    parts = qm.spectra(free, psi)
    @test sum(sum(parts[name]) for name in (:vortical, :sound, :pressure, :squeezed)) * parts.k[2] ≈ qm.energy(free, psi) rtol = 1e-7
    # A hill in the phase makes a flow without vortices, whose spectrum is known.
    s, k = 1.6, [0.1, 1, 1.7]
    hill = 0.3 .* exp.(.-(h.x .^ 2 .+ transpose(h.y) .^ 2) ./ (2 * s^2))
    at = qm.spectra_at(free, sqrt(1.2) .* cis.(hill), k)
    @test at.sound ≈ (1.2 * 1.1^2 / 0.8) .* π .* s^4 .* 0.09 .* k .^ 3 .* exp.(.-(k .* s) .^ 2) rtol = 1e-6
    @test maximum(abs, at.vortical) < 1e-7
    U, W, dt = ripple(1, 1, 0.2), ripple(2, 1, 0.1), 0.004
    given = qm.flux(free, psi, [0.4, 0.9]; V = U, loop = W)
    held = map(step -> qm.flux(free, qm.step(qm.Evolve2D.split_step(h, U .+ W, step; m = 0.8, hbar = 1.1, g = 0.9), psi), [0.4, 0.9]).held, (-dt, dt))
    @test given.up .+ given.pressure .+ given.beams .+ given.loop ≈ (held[2] .- held[1]) ./ 2dt rtol = 2e-3
    wild = randn(rng, ComplexF64, size(h))
    @test !isempty(qm.vortices(free, wild)) && sum(v.sign for v in qm.vortices(free, wild)) == 0
    looks = [abs2.(randn(rng, 32, 64)) for _ in 1:5]
    prompt, late, greedy, half = qm.Fluid.loop(free, 0.3, 0.2), qm.Fluid.loop(free, 0.3, 0.2; delay = 2), qm.Fluid.loop(free, 1e6, 0.2; most = 1.5),
        qm.Fluid.loop(free, k -> qm.fastest_fading(free, k, 0.2) / 2, 0.2; most = 1.5)
    now, then = [qm.look(prompt, n) for n in looks], [qm.look(late, n) for n in looks]
    @test iszero(now[1]) && !iszero(now[2]) && iszero(then[1]) && iszero(then[2]) && then[4] == now[2]
    deep = [qm.look(w, n) for n in looks, w in (greedy, half)]
    @test deep[3, 1] ≈ deep[3, 2] && maximum(abs, deep[3, 1]) <= 1.5
    # With points of one healing length, half a turn in all.
    @test 2 * π^2 / 2 * qm.Fluid.gas(qm.Grid2D(n = 16, length = 16)).longest_step + 2atan(qm.Fluid.gas(qm.Grid2D(n = 16, length = 16)).longest_step) ≈ π

    one_, vortex = ones(32, 64), (x = 0.3, y = 0.2, sign = 1)
    for bad in (() -> qm.Fluid.gas(h; g = 0), () -> qm.Fluid.gas(qm.Grid2D(n = (12, 16), length = 8)), () -> qm.Fluid.box(h, 0, 5), () -> qm.Fluid.flat(a = 1, omega = 0),
                () -> qm.energy(free, ones(3, 3)), () -> qm.energy(free, one_; V = ones(3)), () -> qm.spectra(free, one_; inside = ones(3)), () -> qm.spectra_at(free, one_, 0), () -> qm.vortices(free, one_; inside = ones(3)), () -> qm.flux(free, one_, [0.0]),
                () -> qm.Fluid.loop(free, 1, 0), () -> qm.Fluid.loop(free, NaN, 1), () -> qm.Fluid.loop(free, 1, 1; delay = -1), () -> qm.look(qm.Fluid.loop(free, 1, 1), ones(3)), () -> qm.settle(free, one_, one_, 0),
                () -> qm.imprint(free, one_, [merge(vortex, (x = 9.0,))], 12), () -> qm.imprint(free, one_, [merge(vortex, (sign = 3,))], 12), () -> qm.fastest_fading(free, 1, 0), () -> qm.potential(open_, ones(3)))
        @test_throws ArgumentError bad()
    end
end

@testset "equal point vortices turn about their midpoint" begin
    for sign in (-1, 1)
        pair = qm.Fluid.vortex_pair(; x1 = 1, y1 = 0, x2 = -1, y2 = 0, circulation = sign * 2π, t = π)
        @test pair.omega == sign / 2 && pair.distance == 2
        @test [pair.x1, pair.y1, pair.x2, pair.y2] ≈ [0, sign, 0, -sign] atol = 1e-14
    end
    for r in (1e-200, 1e200)
        pair = qm.Fluid.vortex_pair(; x1 = r, y1 = 0, x2 = -r, y2 = 0, circulation = r * 2π, t = r * π)
        @test pair.y1 / r ≈ 1 && pair.omega * r ≈ 0.5
    end
    @test_throws ArgumentError qm.Fluid.vortex_pair(; x1 = 0, y1 = 0, x2 = 0, y2 = 0, circulation = 1, t = 1)
    @test_throws ArgumentError qm.Fluid.vortex_pair(; x1 = 1, y1 = 0, x2 = 0, y2 = 0, circulation = true, t = 1)
end

@testset "a critically damped wave" begin
    errors = map((16, 32, 64)) do steps
        y = qm.Fluid.damped_mode(; omega = 1, rate = 1, q = 1, p = 0, dt = 1 / steps, steps)
        @test y.loss > 0 && abs((y.q^2 + y.p^2) / 2 + y.loss - 0.5) < 1e-14
        hypot(y.q - 2 / exp(1), y.p + 1 / exp(1))
    end
    @test all(i -> abs(errors[i] / errors[i+1] - 4) < 0.02, 1:2)
    @test_throws ArgumentError qm.Fluid.damped_mode(; omega = 1, rate = 1, q = 1+2im, p = 0, dt = 0.1, steps = 8)
    @test_throws ArgumentError qm.Fluid.damped_mode(; omega = 1, rate = 1, q = 1, p = 0, dt = 0.1, steps = true)
    @test_throws ArgumentError qm.Fluid.damped_mode(; omega = 1, rate = -1, q = 1, p = 0, dt = 0.1, steps = 8)
end

@testset "perturbation theory" begin
    turn = qm.Matrix.eigh([0.3 1-2im 0.4 1im; 1+2im -1 0.2im 2; 0.4 -0.2im 0.7 -1-1im; -1im 2 -1+1im 0]).vectors
    push = [0.2 0.3+0.1im -0.1 0.2; 0.3-0.1im -0.3 0.25im 0.1; -0.1 -0.25im 0.1 0.3; 0.2 0.1 0.3 0.15]
    for (levels, level, within, group) in (([0, 1, 2.5, 4], 2, 0, [2]), ([0, 1, 1, 4], 3, 0, [2, 3]), ([0, 1, 1.05, 4], 2, 0.1, [2, 3]))
        H0 = turn * [i == j ? levels[i] : 0.0 for i in 1:4, j in 1:4] * turn'
        series = qm.Perturb.expand(H0, push, level; order = 12, within)
        @test series.levels == group && series.order == 12 && length(series.energies) == length(series.h) == length(series.states) == 13
        whole, sum12 = qm.Matrix.eigh(H0 + 0.05 * push), qm.at(series, 0.05)
        @test near(sum12.values, whole.values[group], 1e-10)
        @test near(sum12.vectors * sum12.vectors', whole.vectors[:, group] * whole.vectors[:, group]', 1e-9)
        @test all(h -> near(h, h', 1e-12), series.h)
    end
    v, b = 0.4, -0.3                                                       # two levels, whose series stops where they meet
    two = qm.Perturb.expand([0 0; 0 1.0], [0 v; v b], 1; order = 60)
    @test near(two.energies[1:4], [0, 0, -v^2, v^2 * b], 1e-14)
    ends = qm.Perturb.radius(two.energies)
    @test near(ends.radius, 1 / hypot(b, 2v), 5e-3) && near(ends.angle, atan(2v, -b), 1e-2)
    mixed = qm.Perturb.mixing([0 0 0; 0 1 0; 0 0 3.0], [0 0.5 0.2; 0.5 0 0.4; 0.2 0.4 0], 1)
    @test mixed.levels == [2, 3] && near(mixed.amplitudes, [-0.5, -0.2 / 3], 1e-14) && near(mixed.parts, [-0.25, -0.04 / 3], 1e-14)
    flat = [0 0; 0 1.0]
    for bad in (() -> qm.Perturb.expand(flat, [0 1; 1 0], 3), () -> qm.Perturb.expand(flat, [0 1 0; 1 0 0; 0 0 0], 1), () -> qm.Perturb.expand(flat, [0 1; 2 0], 1), () -> qm.Perturb.expand(flat, [0 1; 1 0], 1; order = 201),
                () -> qm.Perturb.expand(flat, [0 1; 1 0], 1; within = -1), () -> qm.Perturb.mixing([1 0; 0 1.0], [0 1; 1 0], 1), () -> qm.Perturb.radius(ones(8)), () -> qm.at(two, 0.1; order = 61))
        @test_throws ArgumentError bad()
    end
end

@testset "Slab sound and filtered feedback" begin
    uniform = qm.Condensate.slab_mode(height = 2, coupling = 2, density = 1, k = 1)
    @test uniform.omega == qm.Condensate.slab_mode(height = 1, coupling = 1, density = 1, k = -1).omega
    @test qm.Condensate.slab_mode(height = 1, coupling = 1, density = 1, k = 0, profile = "sine").planar == 1.5
    @test_throws ArgumentError qm.Condensate.slab_mode(height = 1, coupling = 1, density = 1, k = 0, profile = "other")
    r = qm.Feedback.filtered_moments(omega = uniform.omega, gain = 0.5, bandwidth = 3, noise = 0.2)
    @test r.total / r.inferred ≈ 1.6
    @test_throws ArgumentError qm.Feedback.filtered_moments(omega = 0, gain = 1, bandwidth = 1, noise = 1)
end

@testset "Slab and feedback across large scale ratios" begin
    slab = qm.Condensate.slab_mode
    mode = slab(height = 1, coupling = 1e-200, density = 1, k = 1e-100, m = 1e200)
    @test mode.speed ≈ 1e-200 rtol = 2e-14
    @test mode.omega ≈ 1e-300 rtol = 2e-14
    k = 2.0^-537
    edge = slab(height = 1, coupling = 9 * k / 64, density = k, k = -k, profile = :periodic, hbar = 0.75)
    @test edge.omega == nextfloat(0.0)
    @test slab(height = 1, coupling = 1, density = 1, k = 1, profile = :sine).planar == 1.5
    free = (height = 1, coupling = 0, density = 1)
    @test slab(; free..., k = 1e-100, hbar = 1e-250, m = 1e-200).omega ≈ 5e-251 rtol = 2e-14
    @test slab(; free..., k = 1e100, hbar = 1e280, m = 1e300).omega ≈ 5e179 rtol = 2e-14
    @test slab(height = 1, coupling = 1e-200, density = 1e-200, k = 0, m = 1e-200).speed ≈ 1e-100 rtol = 2e-14

    moments = qm.Feedback.filtered_moments
    r = moments(omega = 1e-100, gain = 1, bandwidth = 1, noise = 2e-200, m = 1e200)
    @test r.inferred ≈ 1e-200 rtol = 2e-14
    @test r.potential ≈ 5e-201 rtol = 2e-14
    r = moments(omega = 1e200, gain = 1e-200, bandwidth = 1, noise = 2e-200, m = 1e200)
    @test r.vv ≈ 1 rtol = 2e-14
    @test r.total ≈ 1e200 rtol = 2e-14
    r = moments(omega = 1e-100, gain = 1e-100, bandwidth = 1e-100, noise = 2e-100, m = 1e200)
    @test r.kinetic ≈ 1e-200 rtol = 2e-14
    @test r.total ≈ 1.5e-200 rtol = 2e-14
end
