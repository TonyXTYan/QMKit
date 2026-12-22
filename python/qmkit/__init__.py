"""QMKit, Python track: units, 1D grids and transforms, the 1D teaching toolkit, 2D evolution, and the physics
behind the demo gallery (phase space, hydrogen, a driven qubit, a Bell test).

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import bell, evolve1d, evolve2d, fourier, packets, phase_space, qubit, scatter, solve1d, units, wells
from .grid import Grid
from .grid2d import Grid2D
from .hydrogen import Hydrogen, hydrogen
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Grid2D", "Hydrogen", "Superposition", "bell", "evolve1d", "evolve2d", "fourier", "hydrogen", "packets",
           "phase_space", "qubit", "scatter", "solve1d", "superpose", "units", "wells"]
