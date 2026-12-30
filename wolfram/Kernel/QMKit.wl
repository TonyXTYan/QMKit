(* ::Package:: *)

(* QMKit in the Wolfram Language. The API is the one that every implementation shares, spec/api.md:

     Needs["QMKit`"]
     well = WellsInfinite[1];           (* wells.infinite(L=1) *)
     well["energy", 1]                  (* Pi^2/2, exact because the input is; WellsInfinite[1.] gives numbers *)
     well["psi", 1, x]                  (* a formula for a symbol, a number for a number, a list for a list *)

   A module and a function of the API make one symbol, WellsInfinite or BellCorrelation. What belongs to an object is asked for by its name in
   the API, as a string. Settings go in their order or by name, WellsInfinite[1, "hbar" -> 2]. Wrong input gives a Failure and a message. *)

BeginPackage["QMKit`"];

QMKit;
UnitsNatural; UnitsSI; UnitsEVNMFS; UnitsAtomic; UnitsLabAtom; UnitsRelativistic; UnitsScaled; UnitsRecoil; UnitsConvert;
GridPeriodic; GridDirichlet; Grid2DPeriodic;
WellsInfinite; WellsFinite; WellsHarmonic;
ScatterBarrier; ScatterWell; ScatterStep; ScatterPiecewise;
PacketsFreeGaussian; FourierBox; Superpose; Solve1DEigen; Solve1DShoot; Solve1DCondensate; Solve2DEigen;
Evolve1DSplitStep; Evolve1DCoupled; Evolve1DAbsorbingMask; Evolve2DSplitStep; Evolve2DFluxTube; Evolve2DAbsorbingMask;
PhaseSpaceWigner; PhaseSpaceCat; Hydrogen;
QubitBloch; QubitRotate; QubitP1; QubitRabi; QubitRamsey;
BellProbabilities; BellCorrelation; BellLocalCorrelation; BellChsh; BellEstimate;
EraserSlits; EraserVisibility; EraserDistinguishability;
GhostEntangled; GhostClassical; GhostThermal;
PathsFree; PathsKinked; PathsAction; PathsMeanArrow;
HomOverlap; HomProbabilities; HomVisibility; HomClassical;
FramesChange; FramesPurity; LatticeOptical; GroverSearch;
ShorPower; ShorOrder; ShorQubits; ShorConvergents; ShorPeriod; ShorFactors; ShorChance; ShorRegister;
IonsGate; IonsDesign; ZenoDriven; ZenoPopulation; ZenoDecay;
HbtLength; HbtG2; HbtFilling;
SpinMatrices; SpinRotation; SpinKernel; SpinTwisted; SpinTwist; SpinEvolve; SpinMoments; SpinSqueezing;
CondensateSlabMode; CondensateTrap; CondensatePolylog;
FermiTrap; FermiIntegral;
TeleportArrows; TeleportFix; TeleportFidelity; TeleportIntact; TeleportRegister; TeleportSwap;
BraggPulse; BraggEffectiveRabi; BraggTwoLevel;
MatrixEigh; MatrixEvolve; MatrixKron;
DensityPure; DensityPartialTrace; DensityReduce; DensityExpect; DensityPurity; DensityEntropy; DensityConcurrence;
LindbladEvolve; LindbladSteady; LindbladStepper; LindbladTrajectory; LindbladMonitor;
FeedbackFilteredMoments; FeedbackOscillator; FieldScalar;
FluidDampedMode; FluidVortexPair; FluidFlat; FluidBox; FluidLikeness; FluidNextGap; FluidLink; FluidNearest; FluidWorldlines; FluidGas;
FockLower; FockBeatWeight; FockPoisson; FockCoherent; FockModes; FockBeamSplitter; FockFermions;
CavityJaynesCummings;
CoolingTrap; CoolingColdest;
LevelsEvolve; LevelsFollow;
PerturbExpand; PerturbMixing; PerturbRadius;
HubbardChain; HubbardLobe;
UncertaintyCovariance; UncertaintyPropagate;
ConventionsConvert; ConventionsFourier; ConventionsInfiniteWell; ConventionsFiniteWell;

Begin["`Private`"];

Get[FileNameJoin[{DirectoryName[$InputFileName], # <> ".wl"}]] & /@
  {"Common", "Units", "Grids", "OneDimension", "Evolve", "PhaseSpace", "Hydrogen", "Spins", "Pairs", "Paths", "Lattice", "Computing", "Atoms", "SmallSystems", "Cooling", "Feedback", "Field", "Fluid", "Levels", "Perturb", "Hubbard", "Around"};

End[];
EndPackage[];
