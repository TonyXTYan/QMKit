"""
QMKit in Julia: quantum mechanics for teaching and simulation.

    import QMKit as qm

    well = qm.Wells.infinite(L = 1)
    qm.energy(well, 1)                      # 4.9348, where ħ = m = 1
    qm.psi.(well, 1, 0:0.1:1)               # one point, or many with a dot

The API is the one that every implementation of QMKit shares (`spec/api.md`), spelled the way Julia does it:

- A module of the API is a module here, with a capital: `qm.Wells`, `qm.Evolve2D`, `qm.PhaseSpace`.
- What belongs to an object is a function that takes the object first: `well.energy(1)` in Python is `qm.energy(well, 1)`.
- Settings are keyword arguments: `qm.Scatter.barrier(V0 = 6, a = 0.5)`.
- Functions of a place or a time take one, and a dot makes them take many. Those that fill a map (`psi_map`, `wigner`, `beam`, `image`,
  `column`) take the two axes and give a matrix.
- Wrong input throws an `ArgumentError` that says what was wrong.
"""
module QMKit

import AbstractFFTs
import FFTW
import LinearAlgebra

"What the constructors give back. It counts as one thing in a broadcast, so `qm.psi.(well, 1, xs)` works."
abstract type Model end
Base.broadcastable(model::Model) = Ref(model)

include("check.jl")

# What belongs to an object: one function for each name, whatever the object. The modules add the methods.
function action end
function amplitude end
function amplitudes end
function arrow end
function at end
function beam end
function beat_period end
function bloch_period end
function blur end
function bogoliubov end
function bound_states end
function chemical end
function classical end
function click end
function cloud end
function coherence end
function column end
function control end
function core end
function correlation end
function density end
function displacement end
function drive end
function edge end
function energy end
function envelope end
function evolve end
function excited end
function fastest_fading end
function fidelity end
function flux end
function follow end
function force end
function fraction end
function frequency end
function from_core end
function fugacity end
function ground end
function image end
function imprint end
function joint end
function k end
function kernel end
function levels end
function look end
function mean_n end
function mean_r end
function mean_x end
function momentum end
function motion end
function numbers end
function occupation end
function opening end
function packet end
function particle end
function parts end
function phase end
function phi end
function polar end
function populations end
function position_matrix end
function potential end
function probabilities end
function probability end
function psi end
function psi_map end
function purity end
function r_matrix end
function radial end
function R end
function quanta end
function rabi end
function rates end
function ripple end
function sample end
function scales end
function series_coeff end
function settle end
function sigma end
function sigma_p end
function sigma_x end
function solve end
function spectra end
function spectra_at end
function step end
function step! end
function stepper end
function straight end
function success end
function survival end
function swing end
function T end
function T_wide end
function teeth end
function thermal end
function to_core end
function total end
function trace end
function transfer end
function variance end
function velocity end
function vortices end
function watched end
function watched_rate end
function wigner end
function x_matrix end
function zener end
function zero_point end

"The number of a basis's lowest level: 0 for the oscillator, 1 for everything else unless it says so."
n_min(basis) = 1

include("units.jl")
include("grid.jl")
include("grid2d.jl")
include("wells.jl")
include("scatter.jl")
include("packets.jl")
include("fourier.jl")
include("superpose.jl")
include("matrix.jl")
include("evolve.jl")
include("solve1d.jl")
include("solve2d.jl")
include("phase_space.jl")
include("hydrogen.jl")
include("qubit.jl")
include("bell.jl")
include("eraser.jl")
include("ghost.jl")
include("paths.jl")
include("hom.jl")
include("frames.jl")
include("lattice.jl")
include("grover.jl")
include("shor.jl")
include("ions.jl")
include("zeno.jl")
include("hbt.jl")
include("spin.jl")
include("condensate.jl")
include("fermi.jl")
include("teleport.jl")
include("bragg.jl")
include("density.jl")
include("lindblad.jl")
include("feedback.jl")
include("field.jl")
include("fluid.jl")
include("fock.jl")
include("cavity.jl")
include("cooling.jl")
include("levels.jl")
include("perturb.jl")
include("hubbard.jl")
include("uncertainty.jl")
include("conventions.jl")

end
