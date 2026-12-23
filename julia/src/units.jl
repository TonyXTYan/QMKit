"Unit systems: bundles of constants to pass to the constructors (CODATA 2022; h, c and e are exact)."
module Units

const PLANCK = 6.62607015e-34
const LIGHT = 299792458.0
const CHARGE = 1.602176634e-19
const ELECTRON = 9.1093837139e-31

const NATURAL = (name = "natural", hbar = 1.0, h = 2π, c = 1.0, m_e = 1.0, length = "1", time = "1", energy = "1", mass = "1")
const SI = (name = "SI", hbar = PLANCK / 2π, h = PLANCK, c = LIGHT, m_e = ELECTRON, length = "m", time = "s", energy = "J", mass = "kg")
const EV_NM_FS = (name = "eV-nm-fs", hbar = PLANCK / 2π / CHARGE * 1e15, h = PLANCK / CHARGE * 1e15, c = LIGHT * 1e-6,
                  m_e = ELECTRON * LIGHT^2 / CHARGE / (LIGHT * 1e-6)^2, length = "nm", time = "fs", energy = "eV", mass = "eV fs^2/nm^2")

end
