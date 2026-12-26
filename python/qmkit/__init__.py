"""QMKit, Python track: units, 1D grids and transforms, the 1D teaching toolkit, 2D evolution, and the physics
behind the demo gallery (phase space, hydrogen, a driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon
interference, quantum reference frames, a tilted lattice, Grover's search, Shor's algorithm, a trapped-ion gate, the quantum
Zeno effect, correlated atoms, large spins, a condensate, a Fermi gas, teleportation and Bragg pulses), a flat quantum fluid, a free field, and
small systems of any kind: Hermitian matrices, levels that change in time, perturbation theory, density matrices with loss, continuous measurement and
feedback, number states, and bosons on a few sites.
Around the formulas: unit systems and a converter, errors carried through any calculation, and textbook conventions.

The API is specified in spec/api.md; conventions are in spec/conventions.md.
"""

from . import (bell, bragg, cavity, condensate, conventions, cooling, density, eraser, evolve1d, evolve2d, feedback, fermi, field, fluid, fock, fourier, frames, ghost, grover, hbt, hom,
               hubbard, ions, lattice, levels, lindblad, matrix, packets, paths, perturb, phase_space, qubit, scatter, shor, solve1d, solve2d, spin, teleport, uncertainty, units, wells,
               zeno)
from .grid import Grid
from .grid2d import Grid2D
from .hydrogen import Hydrogen, hydrogen
from .superpose import Superposition, superpose

__version__ = "0.1.0"
__all__ = ["Grid", "Grid2D", "Hydrogen", "Superposition", "bell", "bragg", "cavity", "condensate", "conventions", "cooling", "density", "eraser", "evolve1d", "evolve2d",
           "feedback", "fermi", "field", "fluid", "fock", "fourier", "frames", "ghost", "grover", "hbt", "hom", "hubbard", "hydrogen", "ions", "lattice", "levels", "lindblad", "matrix",
           "packets", "paths", "perturb", "phase_space", "qubit", "scatter", "shor", "solve1d", "solve2d", "spin", "superpose", "teleport", "uncertainty", "units", "wells", "zeno"]
