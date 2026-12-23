# The Julia in the documents: whatever a comment says a line gives is what it gives, to as many digits as are stated. The blocks of a page run
# in order and share their names, as a reader would run them. In a line such as
#
#     qm.energy(well, 1)        # 4.9348  in units of ...
#
# the comment starts with the value, and two spaces, a comma and a word, or the end of the line close it.

const REPOSITORY = joinpath(@__DIR__, "..", "..")
const NUMBER = r"-?\d+(?:\.\d+)?(?:e-?\d+)?"
const VALUE = r"^([-\d(\[\":]|true|false)"                  # how a value starts, and not a remark
const EXTRA = ["Plots", "Pkg"]                            # a block that needs one of these is left out

numbers(v::Complex) = [real(v), imag(v)]
numbers(v::Real) = [v]
numbers(v) = reduce(vcat, numbers.(collect(v)); init = Float64[])

"Whether the value rounds to the numbers in the text, within one unit of the last digit given; anything else has to be the same."
function agrees(value, said)
    occursin(r"^[(\[]?(true|false|:|\")", said) && return isequal(value, eval(Meta.parse(said)))
    said = replace(said, r"\w+ = " => "", " - " => " -")
    want, got = [m.match for m in eachmatch(NUMBER, said)], numbers(value)
    return length(want) == length(got) && all(zip(want, got)) do (text, v)
        mantissa, power = occursin('e', text) ? split(text, 'e') : (text, "0")
        digits = occursin('.', mantissa) ? length(split(mantissa, '.')[2]) : 0
        abs(v - parse(Float64, text)) <= 0.51 * 10.0^(parse(Int, power) - digits)
    end
end

"Runs a block line by line and gives how many of its values were compared."
function run_block(names::Module, code, place)
    checked, at = 0, firstindex(code)
    while at <= lastindex(code)
        expression, next = Meta.parse(code, at)
        value = Core.eval(names, expression)
        # The parser goes on past a comment, so the expression's own line is the last one before `next` that has code on it.
        said = nothing
        for line in split(code[at:prevind(code, next)], '\n')
            found = match(r"^[^#]*\S\s*# (\(.*?\)|\[.*?\]|\".*?\"|.+?)(?:  |, (?=[a-z])|$)", line)
            isnothing(found) || (said = found[1])
        end
        at = next
        plain = !(expression isa Expr) || !(expression.head in (:(=), :import, :using, :function))
        if plain && !isnothing(said) && occursin(VALUE, said)
            checked += 1
            agrees(value, said) || @error "$place: $expression gives $value, not $said"
            @test agrees(value, said)
        end
    end
    return checked
end

pages = [joinpath("julia", "README.md"); "README.md"; [joinpath(dir, f) for dir in ("docs", "spec") for f in readdir(joinpath(REPOSITORY, dir)) if endswith(f, ".md")]]
@testset "examples in $page" for page in filter(page -> occursin("```julia", read(joinpath(REPOSITORY, page), String)), pages)
    blocks = [String(m[1]) for m in eachmatch(r"^```julia\n(.*?)^```$"ms, read(joinpath(REPOSITORY, page), String))]
    filter!(code -> !any(name -> occursin(Regex("using $name"), code), EXTRA), blocks)
    names = Module(:Page)
    checked = sum(code -> run_block(names, code, page), blocks)
    @test checked > 0
end
