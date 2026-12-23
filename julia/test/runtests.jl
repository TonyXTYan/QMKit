using Test

@testset "QMKit" begin
    include("oracle.jl")
    include("properties.jl")
    include("examples.jl")
end
