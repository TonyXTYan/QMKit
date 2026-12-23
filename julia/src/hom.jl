"Two particles meeting at a beam splitter, after Hong, Ou and Mandel."
module Hom

import ..QMKit: invalid, @positive, @share

"The sign that a kind of particle brings: `:bosons` or `:fermions`."
sign_of(statistics) = Symbol(statistics) === :bosons ? 1 : Symbol(statistics) === :fermions ? -1 : invalid("statistics must be bosons or fermions, got $statistics")

"How alike two Gaussian packets are that arrive `delay` apart, with the spread `sigma` in frequency."
function overlap(delay; sigma, detuning = 0, angle = 0, purity = 1)
    @positive sigma purity
    @share purity
    return purity * cos(angle)^2 * exp(-(purity * sigma * delay)^2 - (detuning / sigma)^2 / 4)
end

"`(coincidence, first, second)`: one in each output, or both in the first or the second."
function probabilities(overlap; reflectivity = 1 / 2, statistics = :bosons)
    @share overlap reflectivity
    R, T, s = reflectivity, 1 - reflectivity, sign_of(statistics) * overlap
    return (coincidence = R^2 + T^2 - 2 * R * T * s, first = R * T * (1 + s), second = R * T * (1 + s))
end

"The depth of the dip against distinguishable particles."
function visibility(overlap; reflectivity = 1 / 2)
    @share overlap reflectivity
    R, T = reflectivity, 1 - reflectivity
    return 2 * R * T * overlap / (R^2 + T^2)
end

"The same for two light pulses with a random phase between them, against pulses far apart."
function classical(overlap; reflectivity = 1 / 2)
    @share overlap reflectivity
    return 1 - 2 * reflectivity * (1 - reflectivity) * overlap
end

end
