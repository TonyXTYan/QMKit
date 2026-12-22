"""QMKit, Python track: units, 1D grids and transforms, the 1D teaching toolkit, 2D evolution, and the physics
behind the demo gallery (phase space, hydrogen, a driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon
interference, quantum reference frames, a tilted lattice, Grover's search, Shor's algorithm, a trapped-ion gate and the
quantum Zeno effect).

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import (bell, eraser, evolve1d, evolve2d, fourier, frames, ghost, grover, hom, ions, lattice, packets, paths, phase_space,
               qubit, scatter, shor, solve1d, units, wells, zeno)
from .grid import Grid
from .grid2d import Grid2D
from .hydrogen import Hydrogen, hydrogen
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Grid2D", "Hydrogen", "Superposition", "bell", "eraser", "evolve1d", "evolve2d", "fourier", "frames", "ghost",
           "grover", "hom", "hydrogen", "ions", "lattice", "packets", "paths", "phase_space", "qubit", "scatter", "shor", "solve1d",
           "superpose", "units", "wells", "zeno"]
