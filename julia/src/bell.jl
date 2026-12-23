"The CHSH test on two spins in the singlet state."
module Bell

import ..QMKit: invalid, @share

"`E = −visibility·cos(a − b)`."
correlation(a, b, visibility = 1) = (@share visibility; -visibility * cos(a - b))

"`(pp, pm, mp, mm)` for the singlet mixed with a share `1 − visibility` of white noise."
function probabilities(a, b, visibility = 1)
    E = correlation(a, b, visibility)
    same, different = (1 + E) / 4, (1 - E) / 4
    return (pp = same, pm = different, mp = different, mm = same)
end

"The local model in which each pair shares a random direction in the plane."
local_correlation(a, b) = (apart = float(a - b); -1 + 2 * abs(rem(apart, 2 * oftype(apart, π), RoundNearest)) / π)

"`|E₁ − E₂ + E₃ + E₄|` for the settings `(a, b), (a, b′), (a′, b), (a′, b′)`."
chsh(E) = length(E) == 4 ? abs(E[1] - E[2] + E[3] + E[4]) : invalid("chsh needs four correlations")

"`(E, sigma_E, S, sigma_S)` from four rows of counts `[pp, pm, mp, mm]`."
function estimate(counts)
    length(counts) == 4 && all(row -> length(row) == 4, counts) || invalid("estimate needs four rows of four counts")
    all(row -> all(>=(0), row), counts) || invalid("counts must not be negative")
    N = map(sum, counts)
    lead = map(((pp, pm, mp, mm),) -> pp + mm - pm - mp, counts)
    E = [n > 0 ? d / n : 0.0 for (n, d) in zip(N, lead)]
    # The spread under a uniform prior, which stays honest for few counts.
    sigma = [sqrt((1 - (d / (n + 2))^2) / (n + 3)) for (n, d) in zip(N, lead)]
    return (E = E, sigma_E = sigma, S = chsh(E), sigma_S = sqrt(sum(abs2, sigma)))
end

end
