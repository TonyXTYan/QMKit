"""QMKit, Python track: units, 1D grids and transforms, the 1D teaching toolkit, and 2D evolution.

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import evolve1d, evolve2d, fourier, packets, scatter, solve1d, units, wells
from .grid import Grid
from .grid2d import Grid2D
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Grid2D", "Superposition", "evolve1d", "evolve2d", "fourier", "packets", "scatter", "solve1d",
           "superpose", "units", "wells"]
