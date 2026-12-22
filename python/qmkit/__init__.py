"""QMKit, Python track: units, 1D grids and transforms, the 1D teaching toolkit, 2D evolution, and the physics
behind the demo gallery (phase space, hydrogen, a driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon
interference, quantum reference frames, a tilted lattice, the quantum Zeno effect, correlated atoms, large spins, a condensate and
teleportation).

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import (bell, condensate, eraser, evolve1d, evolve2d, fourier, frames, ghost, hbt, hom, lattice, packets, paths, phase_space,
               qubit, scatter, solve1d, spin, teleport, units, wells, zeno)
from .grid import Grid
from .grid2d import Grid2D
from .hydrogen import Hydrogen, hydrogen
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Grid2D", "Hydrogen", "Superposition", "bell", "condensate", "eraser", "evolve1d", "evolve2d", "fourier", "frames", "ghost",
           "hbt", "hom", "hydrogen", "lattice", "packets", "paths", "phase_space", "qubit", "scatter", "solve1d", "spin", "superpose",
           "teleport", "units", "wells", "zeno"]
