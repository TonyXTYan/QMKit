"""Unit systems: bundles of constants to pass into constructors (CODATA 2022; h, c and e are exact)."""

import math
from dataclasses import dataclass

_H = 6.62607015e-34          # J s, exact
_C = 299792458.0             # m / s, exact
_E = 1.602176634e-19         # C, exact
_ME = 9.1093837139e-31       # kg, CODATA 2022


@dataclass(frozen=True)
class UnitSystem:
    name: str
    hbar: float
    h: float
    c: float
    m_e: float
    length: str
    time: str
    energy: str
    mass: str


NATURAL = UnitSystem("natural", 1.0, 2 * math.pi, 1.0, 1.0, "1", "1", "1", "1")
SI = UnitSystem("SI", _H / (2 * math.pi), _H, _C, _ME, "m", "s", "J", "kg")
_C_NMFS = _C * 1e9 / 1e15
EV_NM_FS = UnitSystem("eV-nm-fs", _H / (2 * math.pi) / _E * 1e15, _H / _E * 1e15, _C_NMFS,
                      _ME * _C**2 / _E / _C_NMFS**2, "nm", "fs", "eV", "eV fs^2/nm^2")
