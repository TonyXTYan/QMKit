# The split step on an array type that lives apart from ordinary ones and refuses whatever a graphics card would. It has no transforms of its own.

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

@testset "a split step on a device" begin
    g = qm.Grid2D(n = 32, length = 20)
    V, mask, flux = 0.1 .* (g.x .^ 2 .+ g.y' .^ 2), qm.Evolve2D.absorbing_mask(g, 4), qm.Evolve2D.flux_tube(g, 0.3, 1)
    packet(k0) = qm.psi.(qm.Packets.free_gaussian(; sigma0 = 1, x0 = 2, k0), g.x)
    for T in (Float64, Float32), A in (nothing, flux), layer in (mask, Device(mask))     # the mask from either side
        there, lost = zeros(T, size(g)), Device(zeros(T, size(g)))
        host = qm.step(qm.Evolve2D.split_step(g, T.(V), 0.01; mask, A), qm.product(g, packet(1), packet(0)), 20; absorbed = there)
        psi = qm.step(qm.Evolve2D.split_step(g, Device(T.(V)), 0.01; mask = layer, A), qm.product(g, packet(1), packet(0)), 20; absorbed = lost)
        @test psi isa Device{Complex{T}} && Array(psi) ≈ host && Array(lost) ≈ there && sum(there) > 0
    end
    line = g.gx
    @test Array(qm.step(qm.Evolve1D.split_step(line, Device(0.1 .* line.x .^ 2), 0.01), Device(packet(1)), 20)) ≈
          qm.step(qm.Evolve1D.split_step(line, 0.1 .* line.x .^ 2, 0.01), packet(1), 20)
end
