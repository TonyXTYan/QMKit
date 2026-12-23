# The split step on an array type that stands for a graphics card's: it can't be read one number at a time, and it has no transforms of its own.
# Unlike a card's it mixes with ordinary arrays, so `held` checks that the stepper has none of those.

import QMKit as qm
import AbstractFFTs, FFTW, JLArrays

const Device = JLArrays.JLArray
JLArrays.allowscalar(false)
struct OnHost{P}
    plan::P
end
AbstractFFTs.plan_fft!(a::Device{<:Complex}, dims; kw...) = OnHost(FFTW.plan_fft!(Array(a), dims))
AbstractFFTs.plan_ifft!(a::Device{<:Complex}, dims; kw...) = OnHost(FFTW.plan_ifft!(Array(a), dims))
Base.:*(p::OnHost, a::Device) = copyto!(a, p.plan * Array(a))

held(a::AbstractArray) = a isa Device
held(::Union{Nothing, Number, qm.PeriodicGrid, qm.Grid2D, OnHost}) = true
held(parts) = all(name -> held(getfield(parts, name)), fieldnames(typeof(parts)))

@testset "a split step on a device" begin
    g = qm.Grid2D(n = 32, length = 20)
    V, mask, flux = 0.1 .* (g.x .^ 2 .+ g.y' .^ 2), qm.Evolve2D.absorbing_mask(g, 4), qm.Evolve2D.flux_tube(g, 0.3, 1)
    packet(k0) = qm.psi.(qm.Packets.free_gaussian(; sigma0 = 1, x0 = 2, k0), g.x)
    for T in (Float64, Float32), A in (nothing, flux), layer in (mask, Device(mask))     # the mask from either side
        there, lost = zeros(T, size(g)), Device(zeros(T, size(g)))
        host = qm.step(qm.Evolve2D.split_step(g, T.(V), 0.01; mask, A), qm.product(g, packet(1), packet(0)), 20; absorbed = there)
        stepper = qm.Evolve2D.split_step(g, Device(T.(V)), 0.01; mask = layer, A)
        psi = qm.step(stepper, qm.product(g, packet(1), packet(0)), 20; absorbed = lost)
        @test held(stepper) && psi isa Device{Complex{T}} && Array(psi) ≈ host && Array(lost) ≈ there && sum(there) > 0
    end
    line = g.gx
    @test Array(qm.step(qm.Evolve1D.split_step(line, Device(0.1 .* line.x .^ 2), 0.01), Device(packet(1)), 20)) ≈
          qm.step(qm.Evolve1D.split_step(line, 0.1 .* line.x .^ 2, 0.01), packet(1), 20)
end
