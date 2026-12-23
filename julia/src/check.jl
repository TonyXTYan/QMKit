invalid(message) = throw(ArgumentError(message))

"`@positive a b`: each of the named values must be above zero."
macro positive(names...)
    checks = [:($(esc(n)) > 0 || invalid(string($(string(n)), " must be positive, got ", $(esc(n))))) for n in names]
    return Expr(:block, checks..., nothing)
end

"`@nonnegative a b`: none of the named values may be below zero."
macro nonnegative(names...)
    checks = [:($(esc(n)) >= 0 || invalid(string($(string(n)), " must not be negative, got ", $(esc(n))))) for n in names]
    return Expr(:block, checks..., nothing)
end

"`@share a b`: each of the named values must lie from 0 to 1."
macro share(names...)
    checks = [:(0 <= $(esc(n)) <= 1 || invalid(string($(string(n)), " must lie in [0, 1], got ", $(esc(n))))) for n in names]
    return Expr(:block, checks..., nothing)
end

"`@within least <= n <= most`: a number out of its range is refused by name."
macro within(range)
    least, _, name, _, most = range.args
    return quote
        $(esc(range)) || invalid(string($(string(name)), " must lie from ", $(esc(least)), " to ", $(esc(most)), ", got ", $(esc(name))))
        nothing
    end
end

"The numbers as floats of one type: the widest among them, with the whole-number defaults giving way."
floats(values...) = float.(promote(values...))

"""
Two neighbours of a recurrence that stand for `before * e^power` and `now * e^power`, with their size moved into the power when it strays far
from 1. A state can be of ordinary size where its Gaussian or its factorials alone are 0 or infinite.
"""
function tame(before, now, power)
    size = max(abs(before), abs(now))
    (iszero(size) || 0.001 < size < 1000) && return before, now, power
    return before / size, now / size, power + log(size)
end

"The root of a function that rises through zero between `lo` and `hi`, to the last bit."
function bisect(f, lo, hi)
    for _ in 1:200
        mid = (lo + hi) / 2
        (mid <= lo || mid >= hi) && break
        f(mid) < 0 ? (lo = mid) : (hi = mid)
    end
    return (lo + hi) / 2
end
