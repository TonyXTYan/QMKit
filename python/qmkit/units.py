"""Unit systems: bundles of constants to pass into constructors, and a converter between them (CODATA 2022; h, c, e and k_B are exact)."""

import math
import re
from dataclasses import dataclass

import numpy as np

from ._check import positive

_H = 6.62607015e-34          # J s, exact
_C = 299792458.0             # m / s, exact
_E = 1.602176634e-19         # C, exact
_KB = 1.380649e-23           # J / K, exact
_ME = 9.1093837139e-31       # kg, CODATA 2022
_U = 1.66053906892e-27       # kg, CODATA 2022
_A0 = 5.29177210544e-11      # m, CODATA 2022
_EH = 4.3597447222060e-18    # J, CODATA 2022
_HBAR = _H / (2 * math.pi)


@dataclass(frozen=True)
class UnitSystem:
    """`ones` names what equals 1 by choice. `scale` is the size of the units of mass, length, time and temperature in kg, m, s and K,
    or None where the choice leaves them open."""

    name: str
    hbar: float
    h: float
    c: float
    m_e: float
    length: str
    time: str
    energy: str
    mass: str
    k_B: float = 1.0
    m_u: float | None = None
    temperature: str = "1"
    ones: tuple = ()
    scale: tuple | None = None


NATURAL = UnitSystem("natural", 1.0, 2 * math.pi, 1.0, 1.0, "1", "1", "1", "1", ones=("hbar", "m"))
SI = UnitSystem("SI", _HBAR, _H, _C, _ME, "m", "s", "J", "kg", _KB, _U, "K", (), (1.0, 1.0, 1.0, 1.0))
_C_NMFS = _C * 1e9 / 1e15
EV_NM_FS = UnitSystem("eV-nm-fs", _HBAR / _E * 1e15, _H / _E * 1e15, _C_NMFS, _ME * _C**2 / _E / _C_NMFS**2, "nm", "fs", "eV", "eV fs^2/nm^2",
                      _KB / _E, _U * _C**2 / _E / _C_NMFS**2, "K", (), (_E * 1e-12, 1e-9, 1e-15, 1.0))


def _system(name, mass, length, time, temperature, labels, ones=(), **exact):
    """The constants in units of these sizes. `exact` holds those that are 1, or simple, by definition and not by a division that rounds."""
    action = mass * length / time * length
    at = dict(hbar=_HBAR / action, h=_H / action, c=_C * time / length, m_e=_ME / mass, k_B=_KB * temperature / (action / time), m_u=_U / mass)
    at.update(exact)
    if exact.get("hbar") == 1.0:
        at["h"] = 2 * math.pi
    of_length, of_time, of_energy, of_mass, of_temperature = labels
    return UnitSystem(name=name, length=of_length, time=of_time, energy=of_energy, mass=of_mass, temperature=of_temperature, ones=ones,
                      scale=(mass, length, time, temperature), **at)


ATOMIC = _system("atomic", _HBAR / _A0 * _HBAR / _A0 / _EH, _A0, _HBAR / _EH, 1.0, ("a0", "hbar/Eh", "Eh", "m_e", "K"), ("hbar", "m_e", "e", "4 pi eps0"),
                 hbar=1.0, m_e=1.0)
LAB_ATOM = _system("lab-atom", _U, 1e-6, 1e-3, 1e-9, ("um", "ms", "u um^2/ms^2", "u", "nK"), m_u=1.0)


def relativistic(energy):
    """ħ = c = k_B = 1, with energies in eV, keV, MeV, GeV or TeV."""
    powers = {"eV": 1.0, "keV": 1e3, "MeV": 1e6, "GeV": 1e9, "TeV": 1e12}
    if energy not in powers:
        raise ValueError(f"energy must be one of {', '.join(powers)}, got {energy!r}")
    joule = powers[energy] * _E
    labels = (f"hbar c/{energy}", f"hbar/{energy}", energy, f"{energy}/c^2", f"{energy}/k_B")
    return _system(f"relativistic {energy}", joule / _C / _C, _HBAR * _C / joule, _HBAR / joule, joule / _KB, labels, ("hbar", "c", "k_B"), hbar=1.0, c=1.0, k_B=1.0)


def _sizes(base):
    if not isinstance(base, UnitSystem):
        raise ValueError(f"base must be a unit system, got {base!r}")
    if base.scale is None:
        raise ValueError(f"the {base.name} units leave the sizes of mass and length open; units.scaled(m, length, base) sets them")
    return base.scale


def scaled(m, length, base=SI):
    """ħ = m = k_B = 1 for a particle of mass `m`, with this `length` as the unit of length. Both are in the units of `base`."""
    positive(m=m, length=length)
    of_mass, of_length, _, _ = _sizes(base)
    kg, metre = m * of_mass, length * of_length
    second = kg * metre / _HBAR * metre
    labels = ("length", "m length^2/hbar", "hbar^2/(m length^2)", "m", "hbar^2/(m length^2 k_B)")
    return _system("scaled", kg, metre, second, _HBAR / second / _KB, labels, ("hbar", "m", "k_B"), hbar=1.0, k_B=1.0)


def recoil(m, k, base=SI):
    """ħ = k = E_r = k_B = 1, with E_r = ħ²k²/2m, so the mass is ½. `m` and `k` are in the units of `base`."""
    positive(m=m, k=k)
    of_mass, of_length, _, _ = _sizes(base)
    kg, metre = 2 * m * of_mass, of_length / k
    second = kg * metre / _HBAR * metre
    labels = ("1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B")
    return _system("recoil", kg, metre, second, _HBAR / second / _KB, labels, ("hbar", "k", "E_r", "k_B"), hbar=1.0, k_B=1.0)


# Exponents of mass, length, time and temperature.
_QUANTITIES = {
    "mass": (1, 0, 0, 0), "length": (0, 1, 0, 0), "time": (0, 0, 1, 0), "temperature": (0, 0, 0, 1), "energy": (1, 2, -2, 0), "momentum": (1, 1, -1, 0),
    "velocity": (0, 1, -1, 0), "acceleration": (0, 1, -2, 0), "force": (1, 1, -2, 0), "wavenumber": (0, -1, 0, 0), "frequency": (0, 0, -1, 0), "action": (1, 2, -1, 0),
}
_UNITS = {
    "kg": (1.0, "mass"), "g": (1e-3, "mass"), "u": (_U, "mass"), "m_e": (_ME, "mass"), "m": (1.0, "length"), "angstrom": (1e-10, "length"), "a0": (_A0, "length"),
    "s": (1.0, "time"), "min": (60.0, "time"), "Hz": (1.0, "frequency"), "N": (1.0, "force"), "J": (1.0, "energy"), "eV": (_E, "energy"), "Eh": (_EH, "energy"),
    "K": (1.0, "temperature"), "h": (_H, "action"), "hbar": (_HBAR, "action"), "c": (_C, "velocity"), "k_B": (_KB, (1, 2, -2, -1)),
}
_PREFIXES = {"f": 1e-15, "p": 1e-12, "n": 1e-9, "u": 1e-6, "µ": 1e-6, "μ": 1e-6, "m": 1e-3, "c": 1e-2, "k": 1e3, "M": 1e6, "G": 1e9, "T": 1e12}
_PREFIXED = ("g", "m", "s", "Hz", "N", "J", "eV", "K")


def _unit(text):
    """A unit written like "eV fs^2/nm^2": its size in SI units, and its exponents."""
    size, power = 1.0, [0.0] * 4
    halves = text.split("/")
    if len(halves) > 2 or not all(half.split() for half in halves):
        raise ValueError(f"a unit is written like \"eV fs^2/nm^2\", with one / at most, got {text!r}")
    for sign, half in zip((1, -1), halves):
        for word in half.split():
            if word == "1":
                continue
            parts = re.fullmatch(r"([^^]+)(?:\^(-?[0-9]+))?", word)
            name, n = parts.groups() if parts else (word, None)
            factor = 1.0
            if name not in _UNITS and name[:1] in _PREFIXES and name[1:] in _PREFIXED:
                factor, name = _PREFIXES[name[0]], name[1:]
            if name not in _UNITS:
                raise ValueError(f"unknown unit {word!r} in {text!r}")
            of, dims = _UNITS[name]
            n = sign * int(n or 1)
            size *= (factor * of) ** n
            power = [p + n * d for p, d in zip(power, _QUANTITIES.get(dims, dims) if isinstance(dims, str) else dims)]
    return size, power


def _size(of, quantity, power):
    if isinstance(of, UnitSystem):
        return math.prod(s**p for s, p in zip(_sizes(of), power))
    if not isinstance(of, str):
        raise ValueError(f"a unit system or the name of a unit is needed, got {of!r}")
    size, has = _unit(of)
    if any(a != b for a, b in zip(has, power)):
        raise ValueError(f"{of!r} is not a unit of {quantity if isinstance(quantity, str) else list(power)}")
    return size


def convert(value, quantity, source, target):
    """`value` of a `quantity`, from the units of `source` into those of `target`. Each is a unit system or a unit such as "nm" or "u um^2/ms^2"."""
    if isinstance(quantity, str):
        if quantity not in _QUANTITIES:
            raise ValueError(f"quantity must be one of {', '.join(_QUANTITIES)}, or four exponents, got {quantity!r}")
        power = _QUANTITIES[quantity]
    else:
        power = [float(p) for p in quantity]
        if len(power) != 4 or not all(map(math.isfinite, power)):
            raise ValueError("a quantity is a name or the exponents of mass, length, time and temperature")
    factor = _size(source, quantity, power) / _size(target, quantity, power)
    return np.asarray(value, dtype=float) * factor if np.ndim(value) else float(value) * factor
