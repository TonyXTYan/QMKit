# The Julia in the documents: every number in a comment is what its line gives.

module Examples end

@testset "examples in $file" for file in (joinpath("julia", "README.md"), joinpath("docs", "tracks.md"))
    text = read(joinpath(@__DIR__, "..", "..", file), String)
    lines = [line for block in eachmatch(r"```julia\n(.*?)```"s, text) for line in split(block[1], '\n') if !occursin("Pkg", line)]
    checked = 0
    for line in lines
        value = include_string(Examples, String(line))
        said = match(r"# (-?\d+\.\d+)", line)
        isnothing(said) && continue
        digits = length(split(said[1], '.')[2])
        @test round(value; digits) == parse(Float64, said[1])
        checked += 1
    end
    @test checked > 0
end
