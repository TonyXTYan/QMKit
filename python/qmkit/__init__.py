"""QMKit, Python track: units, 1D grids and transforms, the 1D teaching toolkit, 2D evolution, and the physics
behind the demo gallery (phase space, hydrogen, a driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon
interference, quantum reference frames, a tilted lattice, Grover's search, Shor's algorithm, a trapped-ion gate, the quantum
Zeno effect, correlated atoms, large spins, a condensate, teleportation and Bragg pulses).

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import (bell, bragg, condensate, eraser, evolve1d, evolve2d, fourier, frames, ghost, grover, hbt, hom, ions, lattice, packets, paths,
               phase_space, qubit, scatter, shor, solve1d, solve2d, spin, teleport, units, wells, zeno)
from .grid import Grid
from .grid2d import Grid2D
from .hydrogen import Hydrogen, hydrogen
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Grid2D", "Hydrogen", "Superposition", "bell", "bragg", "condensate", "eraser", "evolve1d", "evolve2d", "fourier", "frames", "ghost",
           "grover", "hbt", "hom", "hydrogen", "ions", "lattice", "packets", "paths", "phase_space", "qubit", "scatter", "shor", "solve1d", "solve2d",
           "spin", "superpose", "teleport", "units", "wells", "zeno"]
