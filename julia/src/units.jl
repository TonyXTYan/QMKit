"Unit systems: bundles of constants to pass to the constructors, and a converter between them (CODATA 2022; h, c, e and k_B are exact)."
module Units

import ..QMKit: invalid, @positive

const PLANCK = 6.62607015e-34
const LIGHT = 299792458.0
const CHARGE = 1.602176634e-19
const BOLTZMANN = 1.380649e-23
const ELECTRON = 9.1093837139e-31
const DALTON = 1.66053906892e-27
const BOHR = 5.29177210544e-11
const HARTREE = 4.359744722206e-18
const HBAR = PLANCK / 2π

const NATURAL = (name = "natural", hbar = 1.0, h = 2π, c = 1.0, m_e = 1.0, length = "1", time = "1", energy = "1", mass = "1",
                 k_B = 1.0, m_u = nothing, temperature = "1", ones = ("hbar", "m"), scale = nothing)
const SI = (name = "SI", hbar = PLANCK / 2π, h = PLANCK, c = LIGHT, m_e = ELECTRON, length = "m", time = "s", energy = "J", mass = "kg",
            k_B = BOLTZMANN, m_u = DALTON, temperature = "K", ones = (), scale = (1.0, 1.0, 1.0, 1.0))
const EV_NM_FS = (name = "eV-nm-fs", hbar = PLANCK / 2π / CHARGE * 1e15, h = PLANCK / CHARGE * 1e15, c = LIGHT * 1e-6,
                  m_e = ELECTRON * LIGHT^2 / CHARGE / (LIGHT * 1e-6)^2, length = "nm", time = "fs", energy = "eV", mass = "eV fs^2/nm^2",
                  k_B = BOLTZMANN / CHARGE, m_u = DALTON * LIGHT^2 / CHARGE / (LIGHT * 1e-6)^2, temperature = "K", ones = (), scale = (CHARGE * 1e-12, 1e-9, 1e-15, 1.0))

"The constants in units of these sizes, in kg, m, s and K. `exact` holds those that are 1 by definition and not by a division that rounds."
function system(name, scale, labels, ones; exact...)
    kg, metre, second, kelvin = scale
    action = kg * metre / second * metre
    length, time, energy, mass, temperature = labels
    of = (; name, hbar = HBAR / action, h = get(exact, :hbar, 0) == 1 ? 2π : PLANCK / action, c = LIGHT * second / metre, m_e = ELECTRON / kg, length, time, energy, mass,
          k_B = BOLTZMANN * kelvin / (action / second), m_u = DALTON / kg, temperature, ones, scale)
    return merge(of, NamedTuple(exact))
end

const ATOMIC = system("atomic", (HBAR / BOHR * HBAR / BOHR / HARTREE, BOHR, HBAR / HARTREE, 1.0), ("a0", "hbar/Eh", "Eh", "m_e", "K"),
                      ("hbar", "m_e", "e", "4 pi eps0"); hbar = 1.0, m_e = 1.0)
const LAB_ATOM = system("lab-atom", (DALTON, 1e-6, 1e-3, 1e-9), ("um", "ms", "u um^2/ms^2", "u", "nK"), (); m_u = 1.0)

"ħ = c = k_B = 1, with energies in eV, keV, MeV, GeV or TeV."
function relativistic(energy)
    e = String(energy)
    n = findfirst(==(e), ("eV", "keV", "MeV", "GeV", "TeV"))
    n === nothing && invalid("energy must be one of eV, keV, MeV, GeV, TeV, got $e")
    joule = (1.0, 1e3, 1e6, 1e9, 1e12)[n] * CHARGE
    return system("relativistic $e", (joule / LIGHT / LIGHT, HBAR * LIGHT / joule, HBAR / joule, joule / BOLTZMANN), ("hbar c/$e", "hbar/$e", e, "$e/c^2", "$e/k_B"),
                  ("hbar", "c", "k_B"); hbar = 1.0, c = 1.0, k_B = 1.0)
end

function sizes(base)
    base isa NamedTuple && haskey(base, :scale) || invalid("base must be a unit system, got $base")
    base.scale === nothing && invalid("the $(base.name) units leave the sizes of mass and length open; Units.scaled(; m, length, base) sets them")
    return base.scale
end

"Where ħ = k_B = 1 and a unit of mass is `kg`, one of length `metre`."
function quantum(name, kg, metre, labels, ones)
    second = kg * metre / HBAR * metre
    return system(name, (kg, metre, second, HBAR / second / BOLTZMANN), labels, ones; hbar = 1.0, k_B = 1.0)
end

"ħ = m = k_B = 1 for a particle of mass `m`, with this `length` as the unit of length. Both are in the units of `base`."
function scaled(; m, length, base = SI)
    @positive m length
    kg, metre = sizes(base)
    return quantum("scaled", m * kg, length * metre, ("length", "m length^2/hbar", "hbar^2/(m length^2)", "m", "hbar^2/(m length^2 k_B)"), ("hbar", "m", "k_B"))
end

"ħ = k = E_r = k_B = 1, with E_r = ħ²k²/2m, so the mass is ½. `m` and `k` are in the units of `base`."
function recoil(; m, k, base = SI)
    @positive m k
    kg, metre = sizes(base)
    return quantum("recoil", 2 * m * kg, metre / k, ("1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B"), ("hbar", "k", "E_r", "k_B"))
end

"Exponents of mass, length, time and temperature."
const QUANTITIES = (mass = (1, 0, 0, 0), length = (0, 1, 0, 0), time = (0, 0, 1, 0), temperature = (0, 0, 0, 1), energy = (1, 2, -2, 0), momentum = (1, 1, -1, 0),
                    velocity = (0, 1, -1, 0), acceleration = (0, 1, -2, 0), force = (1, 1, -2, 0), wavenumber = (0, -1, 0, 0), frequency = (0, 0, -1, 0), action = (1, 2, -1, 0))
const UNITS = Dict(
    "kg" => (1.0, QUANTITIES.mass), "g" => (1e-3, QUANTITIES.mass), "u" => (DALTON, QUANTITIES.mass), "m_e" => (ELECTRON, QUANTITIES.mass),
    "m" => (1.0, QUANTITIES.length), "angstrom" => (1e-10, QUANTITIES.length), "a0" => (BOHR, QUANTITIES.length),
    "s" => (1.0, QUANTITIES.time), "min" => (60.0, QUANTITIES.time), "Hz" => (1.0, QUANTITIES.frequency), "N" => (1.0, QUANTITIES.force),
    "J" => (1.0, QUANTITIES.energy), "eV" => (CHARGE, QUANTITIES.energy), "Eh" => (HARTREE, QUANTITIES.energy), "K" => (1.0, QUANTITIES.temperature),
    "h" => (PLANCK, QUANTITIES.action), "hbar" => (HBAR, QUANTITIES.action), "c" => (LIGHT, QUANTITIES.velocity), "k_B" => (BOLTZMANN, (1, 2, -2, -1)))
const PREFIXES = Dict('f' => 1e-15, 'p' => 1e-12, 'n' => 1e-9, 'u' => 1e-6, 'µ' => 1e-6, 'μ' => 1e-6, 'm' => 1e-3, 'c' => 1e-2, 'k' => 1e3, 'M' => 1e6, 'G' => 1e9, 'T' => 1e12)
const PREFIXED = ("g", "m", "s", "Hz", "N", "J", "eV", "K")

"A unit written like \"eV fs^2/nm^2\": its size in SI units, and its exponents."
function unit(text)
    halves = split.(split(text, '/'))
    (Base.length(halves) > 2 || any(isempty, halves)) && invalid("a unit is written like \"eV fs^2/nm^2\", with one / at most, got \"$text\"")
    size, power = 1.0, (0, 0, 0, 0)
    for (sign, half) in zip((1, -1), halves), word in half
        word == "1" && continue
        parts = match(r"^([^^]+)(?:\^(-?[0-9]+))?$", word)
        name, n = parts === nothing ? (word, nothing) : parts.captures
        factor = 1.0
        if !haskey(UNITS, name) && haskey(PREFIXES, first(name)) && chop(name; head = 1, tail = 0) in PREFIXED
            factor, name = PREFIXES[first(name)], chop(name; head = 1, tail = 0)
        end
        haskey(UNITS, name) || invalid("unknown unit \"$word\" in \"$text\"")
        of, dims = UNITS[name]
        times = sign * (n === nothing ? 1 : parse(Int, n))
        size *= (factor * of)^times
        power = power .+ times .* dims
    end
    return size, power
end

size_of(of, _, power) = prod(sizes(of) .^ power)
function size_of(of::Union{AbstractString,Symbol}, quantity, power)
    size, has = unit(String(of))
    all(has .== power) || invalid("\"$of\" is not a unit of $quantity")
    return size
end

"`value` of a `quantity`, from the units of `source` into those of `target`. Each is a unit system or a unit such as \"nm\" or \"u um^2/ms^2\"."
function convert(value, quantity, source, target)
    if quantity isa Union{AbstractString,Symbol}
        haskey(QUANTITIES, Symbol(quantity)) || invalid("quantity must be one of $(join(keys(QUANTITIES), ", ")), or four exponents, got $quantity")
        power = QUANTITIES[Symbol(quantity)]
    else
        power = Tuple(quantity)
        Base.length(power) == 4 && all(isfinite, power) || invalid("a quantity is a name or the exponents of mass, length, time and temperature")
    end
    return value * (size_of(source, quantity, power) / size_of(target, quantity, power))
end

end
