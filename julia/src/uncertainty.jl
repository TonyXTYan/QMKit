"Errors carried through any calculation."
module Uncertainty

import ..QMKit: invalid
import LinearAlgebra: Diagonal, diag

const STEP = 0.1 # of an error: how far the derivative looks to either side, and twice as far
# Where five points stand for a normal distribution, in standard deviations, and what each weighs: exact for powers up to the ninth.
const NEAR, FAR = sqrt(5 - sqrt(10)), sqrt(5 + sqrt(10))
const FIVE = ((NEAR, (7 + 2sqrt(10)) / 60), (-NEAR, (7 + 2sqrt(10)) / 60), (FAR, (7 - 2sqrt(10)) / 60), (-FAR, (7 - 2sqrt(10)) / 60))
const ROUNDING = 1e-15 # as a share of the largest number that goes in: less than this is nothing
const LOW, HIGH = 0.15865525393145705, 0.8413447460685429 # the shares of a normal distribution below −σ and below +σ

checked(errors) = all(v -> v >= 0 && isfinite(v), errors) || invalid("errors must be numbers that are not negative")

"The covariance matrix of these `errors` with this `correlation` matrix."
function covariance(errors, correlation)
    checked(errors)
    n = length(errors)
    size(correlation) == (n, n) && all(isone, diag(correlation)) || invalid("correlation must be a square matrix, as large as errors is long, with 1 on its diagonal")
    out = float.(correlation .* (errors * errors'))
    root(out)
    return out
end

"""
The lower triangle L with LLᵀ = cov. A direction without spread gives a column of zeros. Where next to nothing is left of a direction, it counts if
the rest of the matrix agrees with it, and as the rounding of the matrix if not.
"""
function root(cov)
    all(isfinite, cov) && all(abs.(cov .- cov') .<= 1e-9 .* abs.(cov)) || invalid("a covariance matrix must be symmetric and finite")
    n = size(cov, 1)
    s = sqrt.(max.(diag(cov), 0))
    L = zeros(n, n)
    for j in 1:n
        less(i, m) = cov[i, m] - sum(L[i, k] * L[m, k] for k in 1:j-1; init = 0.0)
        rest(i) = less(i, j)
        left, slack = rest(j), 1e-10 * s[j]^2
        agrees() = all(i -> rest(i)^2 / left <= less(i, i) + 1e-10 * s[i]^2, j+1:n)
        if left > slack || (left > j * ROUNDING * s[j]^2 && agrees())
            L[j, j] = sqrt(left)
            for i in j+1:n
                L[i, j] = rest(i) / L[j, j]
            end
        elseif left < -slack || any(i -> abs(rest(i)) > 1e-5 * s[j] * s[i], j+1:n)
            invalid("no set of errors has this covariance matrix: it is not positive")
        end
    end
    return L
end

function spread(errors::AbstractVector, n)
    length(errors) == n || invalid("errors must hold one number for each value, or be their covariance matrix")
    checked(errors)
    return float.(errors), Matrix{Float64}(Diagonal(errors))
end
function spread(cov::AbstractMatrix, n)
    size(cov) == (n, n) || invalid("a covariance matrix must have one row and one column for each value")
    return sqrt.(max.(float.(diag(cov)), 0)), root(cov)
end
spread(error::Real, n) = spread([error], n)

"How far apart `x - by` and `x + by` are, once rounded."
apart(x, by) = (x + by) - (x - by)

"What `f` gives, as a list of real numbers of one length."
function ask(f, x, long = nothing)
    out = f(x...)
    out isa Union{Real,AbstractVector{<:Real},Tuple{Real,Vararg{Real}}} && !isempty(out) || invalid("f must give a real number or a list of them")
    list = out isa Real ? [float(out)] : collect(float.(out))
    long === nothing || length(list) == long || invalid("f must give as many numbers each time")
    return list, out isa Real
end
function finite(f, x, long = nothing)
    list, one = ask(f, x, long)
    all(isfinite, list) || invalid("f gives $list at $x, which lies within the errors")
    return list, one
end

"The derivatives, and how far f strays from its tangent along each direction of the errors and where two of them go together."
function derivative(f, x, sigma, L, centre)
    n, q = length(x), length(centre)
    slope = zeros(n, q) # what a whole error in each input changes, on the tangent
    for i in findall(>(0), sigma)
        at(s) = first(finite(f, [k == i ? x[k] + s * STEP * sigma[i] : x[k] for k in 1:n], q))
        near, far = apart(x[i], STEP * sigma[i]), apart(x[i], 2STEP * sigma[i])
        slope[i, :] = sigma[i] .* (4 .* (at(1) .- at(-1)) ./ near .- (at(2) .- at(-2)) ./ far) ./ 3
    end
    along = [sum(sigma[i] > 0 ? L[i, j] * slope[i, o] / sigma[i] : 0.0 for i in 1:n) for j in 1:n, o in 1:q]
    used = [j for j in 1:n if any(!iszero, L[:, j])]
    square, shift, size = zeros(q), zeros(q), abs.(centre)
    stray = try
        beside = Dict{Int,Vector{Float64}}()
        for j in used
            mean, mean2 = zeros(q), zeros(q)
            for (z, w) in FIVE
                value = first(ask(f, x .+ z .* L[:, j], q))
                get!(beside, j, value)
                off = value .- centre .- z .* along[j, :]
                size = max.(size, abs.(value))
                mean .+= w .* off
                mean2 .+= w .* off .^ 2
            end
            shift .+= mean
            square .+= mean2 .- mean .^ 2
        end
        for (a, j) in enumerate(used), k in used[a+1:end]
            both = first(ask(f, x .+ NEAR .* (L[:, j] .+ L[:, k]), q))
            square .+= ((both .- beside[j] .- beside[k] .+ centre) ./ NEAR^2) .^ 2
        end
        map(square, shift) do s, m
            v = sqrt(max(s, 0) + m^2)
            isnan(v) ? Inf : v
        end
    catch error
        error isa Union{ArgumentError,DomainError} || rethrow() # f does not accept what lies within the errors
        fill(Inf, q)
    end
    s = sqrt.(vec(sum(abs2, along; dims = 1)))
    # Where all that f does is lost in the rounding, which the short step of the derivative magnifies, f counts as constant.
    share = [a <= ROUNDING * all && b <= ROUNDING / STEP * all ? 0.0 : a / b for (a, b, all) in zip(stray, s, size)]
    return slope, along, stray, s, share
end

function drawn(random)
    v = random()
    0 <= v < 1 || invalid("random must give numbers from 0 up to but not 1, got $v")
    return v
end

"Normal numbers from pairs of even ones (Box and Muller)."
function normals(random, count)
    out = Float64[]
    while length(out) < count
        u, v = drawn(random), drawn(random)
        r = sqrt(-2 * log1p(-u))
        push!(out, r * cos(2π * v), r * sin(2π * v))
    end
    return resize!(out, count)
end

function quantile(sorted, share)
    at = share * (length(sorted) - 1)
    i = floor(Int, at)
    return sorted[i+1] + (at - i) * (sorted[i+2] - sorted[i+1])
end

"""
    propagate(f, values, errors; method = :auto, tolerance = 0.1, samples = 2000, random = rand)

Carries the errors of `values` through `f(values...)`, which gives a number or a list of them. `errors` holds one standard deviation for each value,
or is their covariance matrix.
"""
function propagate(f, values, errors; method = :auto, tolerance = 0.1, samples = 2000, random = rand)
    way = Symbol(method)
    way in (:auto, :derivative, :sampling) || invalid("method must be auto, derivative or sampling, got $method")
    tolerance >= 0 || invalid("tolerance must not be negative, got $tolerance")
    isinteger(samples) && samples >= 10 || invalid("samples must be a whole number from 10, got $samples")
    x = values isa Real ? [float(values)] : collect(float.(values))
    !isempty(x) && all(isfinite, x) || invalid("values must be a list of finite numbers")
    sigma, L = spread(errors, length(x))
    any(i -> sigma[i] > 0 && iszero(apart(x[i], STEP * sigma[i])), eachindex(x)) &&
        invalid("an error is too small beside its value to be told from none: give the value from a nearer origin, or an error of 0")
    centre, one = finite(f, x)
    q = length(centre)
    list(v) = one ? v[1] : collect(v)
    square(m) = one ? m[1, 1] : m
    told = (nonlinearity = nothing, linear = nothing, contributions = nothing)
    if way != :sampling
        slope, along, stray, s, share = derivative(f, x, sigma, L, centre)
        cov = along' * along
        linear = all(<=(tolerance), share)
        told = (nonlinearity = list(share), linear, contributions = one ? abs.(slope[:, 1]) : abs.(slope))
        if linear || way == :derivative
            return (value = list(centre), sigma = list(s), low = list(centre .- s), high = list(centre .+ s), mean = list(centre), method = :derivative,
                    sigma_error = list(stray), told..., covariance = square(Matrix(cov)))
        end
    end
    n, count = length(x), Int(samples)
    z = reshape(normals(random, count * n), n, count)
    y = reduce(hcat, [first(finite(f, x .+ L * z[:, s], q)) for s in 1:count])
    off = y .- y[:, 1] # counted from the first sample, so that a large offset costs no digits
    lead = vec(sum(off; dims = 2)) ./ count
    mean, off = y[:, 1] .+ lead, off .- lead
    cov = off * off' ./ (count - 1)
    s = sqrt.(diag(cov))
    known = map(1:q) do o
        second = s[o]^2 * (count - 1) / count
        second > 0 ? s[o] * sqrt(max(sum(abs2 ∘ abs2, off[o, :]) / count / second^2 - 1, 0) / 4count) : 0.0
    end
    sorted = [sort(y[o, :]) for o in 1:q]
    return (value = list(centre), sigma = list(s), low = list(quantile.(sorted, LOW)), high = list(quantile.(sorted, HIGH)), mean = list(mean), method = :sampling,
            sigma_error = list(known), told..., covariance = square(cov))
end

end
