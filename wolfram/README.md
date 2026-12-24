# QMKit in the Wolfram Language

Everything in the [QMKit API](../spec/api.md) as a paclet with no dependencies. It reproduces the same [reference table](../oracle/oracle.csv) as the other
implementations, and where there is a closed form, exact input gives an exact answer and a symbol gives a formula.

```sh
git clone https://github.com/TonyXTYan/QMKit
```

Then, in a notebook or a script:

```wl
PacletDirectoryLoad["QMKit/wolfram"];   (* where you cloned it to *)
Needs["QMKit`"]

WellsInfinite[1]["energy", 1]                     (* Pi^2/2  in units where hbar = m = 1 *)
WellsInfinite[L, m, h]["energy", n]               (* (h^2 n^2 Pi^2)/(2 L^2 m) *)
ScatterBarrier[6, 0.5]["T", 4.5]                  (* 0.439293 *)
Hydrogen[]["position_matrix", {2, 1, 0}, {1, 0, 0}]   (* {0, 0, (128 Sqrt[2])/243} *)

(* the same barrier, met by a wavepacket *)
grid = GridPeriodic[512, 80];
packet = PacketsFreeGaussian[1, -15, 3];
stepper = Evolve1DSplitStep[grid, 6 grid["coverage", 0, 0.5], 0.005];
psi = stepper["step", packet["psi", grid["x"]], 2000];
grid["integrate", Abs[psi]^2 Boole[Thread[grid["x"] > 0.5]]]   (* 0.440896  gets through *)
ListLinePlot[Transpose[{grid["x"], Abs[psi]^2}], PlotRange -> All]
```

## From the API to the Wolfram Language

| In the API | Here |
|---|---|
| a function of a module, `bell.correlation(a, b)` | one symbol, `BellCorrelation[a, b]` |
| a constructor, `wells.infinite(L=1)` | the same: `WellsInfinite[1]` |
| what belongs to an object, `well.energy(1)`, `well.count` | its name in the API as a string: `well["energy", 1]`, `well["count"]` |
| settings, `hbar=2` | in their order, or by name: `WellsInfinite[1, "hbar" -> 2]` |
| `Grid.periodic`, `Grid.dirichlet`, `Grid2D.periodic` | `GridPeriodic`, `GridDirichlet`, `Grid2DPeriodic` |
| `units.SI`, `units.EV_NM_FS`, `units.ATOMIC`, `units.LAB_ATOM` | `UnitsSI["hbar"]`, `UnitsEVNMFS["m_e"]`, `UnitsAtomic`, `UnitsLabAtom` |
| `units.convert`, `uncertainty.propagate`, `conventions.infinite_well` | `UnitsConvert`, `UncertaintyPropagate`, `ConventionsInfiniteWell` |
| a record, `{plus, minus}` | an association with those keys |

`?WellsInfinite` says what the settings are, and `well["properties"]` lists what an object can be asked.

- **Places and times** can be one number, a list or a symbol. The maps (`psi_map`, `wigner`, `beam`, `image`, `column`) take two lists and give a matrix.
- **Counting:** lists start at 1, so the band 0 of `"populations"` is its first entry, and Alice's answer 0 the first row of `TeleportArrows`. The parts of a system (`keep`) and the jumps
  of `Lindblad…` count from 1 too. Numbers with a
  meaning of their own (levels, bands, readings, answers) stay as in the API.
- **Exact or not** follows the input, as usual: `SpinKernel[1/2]` has square roots of 3, `SpinKernel[0.5]` has machine numbers. Grids, stepping, `Solve1D`, `Solve2D`, `Levels`,
  `ScatterPiecewise`, `LatticeOptical`, `BraggPulse` and Shor's register are numerical. `WellsFinite` finds its levels to as many digits as the input has.
  `UncertaintyPropagate`, what a `FluidGas` does with a wave, `LindbladStepper`, `LindbladTrajectory`, `LindbladMonitor` and the `"ground"` and `"evolve"` of a `HubbardChain` are numerical as well. In the other functions for small systems a symbol stands for a real number.
- **Wrong input** gives a message and a `Failure` that say what was wrong.
- **A loop** of `FluidGas` cannot change in place either: `loop["look", density]` gives `{potential, loop}`.
- **`"step"` with an array for `"absorbed"`** gives `{psi, absorbed}`, because an argument cannot be changed in place here.

## No result rests on Wolfram alone

QMKit does not need Wolfram: the other implementations are built, tested and used without it and without its licence, and this paclet is an extra.
Whatever it can be asked is also compared with numbers that something else worked out:

- the 1504 reference values, which come from mpmath. The formulas are held to them with exact numbers put in as well;
- for what those do not reach, the values of the Python version in [`Tests/python.json`](Tests/python.json), written by
  [`Tests/python.py`](Tests/python.py): once with exact numbers put in at the start, and once with the formula worked out in symbols and the numbers
  put in at the end.

A comparison at some points is a check and not a proof. A result that only Wolfram gives has to be named in `onlyWolfram` in
[`Tests/Oracle.wlt`](Tests/Oracle.wlt) and here, and the tests fail for one that is not. **At present there is none.**

## Tests

```sh
wolframscript -file wolfram/Tests/run.wls
```

They include every example in the documentation. They need a Wolfram kernel with a licence, or Wolfram's cloud. [`tools/check_all.sh`](../tools/check_all.sh) runs them where there is a `wolframscript`. They have passed on
version 15.0.1; older ones are untried. A module that this paclet leaves out on purpose is named in `leftOut` in [`Tests/Oracle.wlt`](Tests/Oracle.wlt); a new one in the
reference table that is not there fails the test.
