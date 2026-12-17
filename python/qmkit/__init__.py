"""QMKit, Python track: units, 1D grids and transforms, and the 1D teaching toolkit.

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import evolve1d, fourier, packets, scatter, solve1d, units, wells
from .grid import Grid
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Superposition", "evolve1d", "fourier", "packets", "scatter", "solve1d", "superpose", "units",
           "wells"]
