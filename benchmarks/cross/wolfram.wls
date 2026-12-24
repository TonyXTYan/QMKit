#!/usr/bin/env wolframscript
(* Cross-language QMKit benchmark: the Wolfram paclet.
       wolframscript -file benchmarks/cross/wolfram.wls [repeats] [warmups] [threads]
   threads is 1 unless given, as in the other tracks; 0 leaves the kernel's own choice. *)
$Messages = {OutputStream["stderr", 2]};
root = ParentDirectory[DirectoryName[ExpandFileName[$InputFileName]], 2];
PacletDirectoryLoad[FileNameJoin[{root, "wolfram"}]];
Needs["QMKit`"];

given = ToExpression /@ Rest[$ScriptCommandLine];
{repeats, warmups, threads} = Join[given, Drop[{5, 2, 1}, Length[given]]];
fail[why__] := (WriteString["stderr", why, "\n"]; Exit[1]);
If[Not[VectorQ[{repeats, warmups}, IntegerQ[#] && # >= 1 &]] || Not[IntegerQ[threads] && threads >= 0], fail["positive repeats/warmups required"]];
(* The kernel on Apple silicon has no MKL: its linear algebra is Apple's, which run.sh holds to one thread by VECLIB_MAXIMUM_THREADS. *)
If[threads > 0, SetSystemOptions["ParallelOptions" -> (# -> threads & /@ Intersection[{"ParallelThreadNumber", "MKLThreadNumber"}, Keys["ParallelOptions" /. SystemOptions["ParallelOptions"]]])]];

rows = {};
SetAttributes[measure, HoldAll];
measure[case_, params_, run_, check_] := Module[{samples, out, got},
  Do[run, {warmups}];
  samples = Table[1000. First[AbsoluteTiming[out = run;]], {repeats}];
  got = N[check[out]];
  If[Not[VectorQ[Values[got], NumericQ]], fail["not a number: ", case, " ", ToString[{params, Short[got]}]]];
  AppendTo[rows, <|"case" -> case, "params" -> params, "samples_ms" -> samples, "median_ms" -> Median[samples], "min_ms" -> Min[samples],
    "max_ms" -> Max[samples], "spread_ms" -> Max[samples] - Min[samples], "check" -> got|>]];

gaussian[x_, t_, sigma_, x0_, k_] := With[{z = 1. + I t/(2 sigma^2)},
  (2 Pi sigma^2)^(-1/4.)/Sqrt[z] Exp[-(x - x0 - k t)^2/(4 sigma^2 z) + I k (x - x0 - k t/2)]];
waveCheck[exact_, cell_] := Function[psi, <|"l2" -> Sqrt[Total[Abs[psi - exact]^2, Infinity] cell], "norm" -> Total[Abs[psi]^2, Infinity] cell|>];
levelCheck[continuum_] := Function[found, <|"energy0" -> First[found["energies"]], "rel" -> Max[Abs[found["energies"]/continuum - 1]]|>];

Do[Module[{grid = GridPeriodic[n, 32], x, psi0, exact, zero = ConstantArray[0., n]},
  x = grid["x"]; psi0 = gaussian[x, 0, 0.6, -4, 5]; exact = gaussian[x, 1, 0.6, -4, 5];
  measure["free1d", <|"n" -> n, "dt" -> 0.01, "steps" -> 100|>, Evolve1DSplitStep[grid, zero, 0.01]["step", psi0, 100], waveCheck[exact, grid["dx"]]]],
  {n, {64, 128, 256, 512, 1024}}];

Module[{grid = GridPeriodic[512, 20], x, psi0, exact, V},
  x = grid["x"]; psi0 = Pi^(-1/4.) Exp[-x^2/2] + 0. I; exact = psi0 Exp[-1. I]; V = x^2/2;
  Do[With[{dt = 2./steps},
    measure["harmonic1d_time", <|"n" -> 512, "dt" -> dt, "steps" -> steps|>, Evolve1DSplitStep[grid, V, dt]["step", psi0, steps], waveCheck[exact, grid["dx"]]]],
    {steps, {10, 20, 40, 80, 160}}]];

Do[Module[{grid = Grid2DPeriodic[n, 24], x, y, psi0, exact, zero = ConstantArray[0., {n, n}]},
  {x, y} = {grid["x"], grid["y"]};
  psi0 = KroneckerProduct[gaussian[x, 0, 0.7, -3, 2], gaussian[y, 0, 0.8, 1, -1]];
  exact = KroneckerProduct[gaussian[x, 1, 0.7, -3, 2], gaussian[y, 1, 0.8, 1, -1]];
  measure["free2d", <|"n" -> n, "dt" -> 0.025, "steps" -> 40|>, Evolve2DSplitStep[grid, zero, 0.025]["step", psi0, 40], waveCheck[exact, grid["dA"]]]],
  {n, {32, 64, 128, 256}}];

Do[Module[{grid = GridDirichlet[n, 0, 1], zero = ConstantArray[0., n]},
  measure["eigen1d_box", <|"n" -> n, "count" -> 3|>, Solve1DEigen[zero, grid, "count" -> 3], levelCheck[N[(Pi Range[3])^2/2]]]],
  {n, {63, 127, 255, 511, 1023}}];

Do[Module[{grid = Grid2DPeriodic[n, {3, 2}], zero = ConstantArray[0., {n, n}], j = N[Range[n - 1]]},
  measure["eigen2d_box", <|"n" -> n, "count" -> 6|>, Solve2DEigen[zero, grid, "count" -> 6],
    levelCheck[Take[Sort[Flatten[Outer[Plus, (Pi j/3)^2/2, (Pi j/2)^2/2]]], 6]]]],
  {n, {12, 24, 48, 72}}];

Module[{width = 1.3, energies = Flatten[ConstantArray[{0.2, 0.8, 1., 1. + 10.^-10, 1.2, 4.}, 20]], expected},
  expected = Function[e, If[e == 1, 1/(1 + width^2/2), With[{w = Sqrt[2 Abs[e - 1]] width}, 1/(1 + If[e < 1, Sinh[w], Sin[w]]^2/(4 e Abs[e - 1]))]]] /@ energies;
  measure["rectangular_barrier", <|"energies" -> Length[energies], "height" -> 1, "width" -> width|>,
    With[{barrier = ScatterPiecewise[{0, width}, {0, 1, 0}]}, With[{shot = barrier["solve", #]}, {shot["T"], shot["R"]}] & /@ energies],
    Function[out, <|"T" -> out[[6, 1]], "max_abs" -> Max[Abs[out[[All, 1]] - expected]], "flux" -> Max[Abs[Total[out, {2}] - 1]]|>]]];

Do[measure["bragg_square", <|"order" -> 1, "rabi" -> 4, "width" -> 0.8, "offset" -> 0.13, "step" -> step|>,
  BraggPulse[1, 4., 0.8, "square", "step" -> step]["amplitudes", 0.13],
  Function[out, With[{transfer = Abs[First[Pick[out["psi"], out["orders"], 1]]]^2}, <|"transfer" -> transfer, "abs_err" -> Abs[transfer - 0.88335341101115]|>]]],
  {step, {0.1, 0.05, 0.025, 0.0125, 0.00625}}];

vorticesFor[n_] := With[{place = Function[{i, by}, (Mod[(i + 0.5) by, 1] - 0.5) 0.9 0.89 n]},
  Table[<|"x" -> place[i, 0.7548776662466927], "y" -> place[i, 0.5698402909980532], "sign" -> If[OddQ[i], 1, -1]|>, {i, 0, 47}]];
Do[Module[{grid = Grid2DPeriodic[n, n], gas, side = 0.89 n, V, still, psi, evolved, steps = 80},
  gas = FluidGas[grid]; V = FluidBox[grid, side, 5];
  still = gas["settle", Sqrt[Clip[1 - V, {0, Infinity}]], V, 4];
  psi = gas["settle", gas["imprint", still, vorticesFor[n], side], V, 2];
  measure["fluid_evolve", <|"n" -> n, "dt" -> 0.25, "steps" -> steps|>, Evolve2DSplitStep[grid, V, 0.25, "g" -> 1]["step", psi, steps],
    Function[wave, <|"energy" -> gas["energy", wave, V], "vortices" -> Length[gas["vortices", wave]], "norm" -> grid["dA"] Total[Abs[wave]^2, 2]|>]];
  evolved = Evolve2DSplitStep[grid, V, 0.25, "g" -> 1]["step", psi, steps];
  measure["fluid_spectra", <|"n" -> n|>, gas["spectra", evolved],
    Function[out, <|"sound" -> Total[out["sound"]], "vortical" -> Total[out["vortical"]], "rings" -> Length[out["k"]]|>]]],
  {n, {128, 256}}];

revision = RunProcess[{"git", "-C", root, "rev-parse", "HEAD"}];
WriteString["stdout", ExportString[<|"schema" -> 2, "track" -> "wolfram", "source_revision" -> If[revision["ExitCode"] == 0, StringTrim[revision["StandardOutput"]], Null],
  "runtime" -> $Version, "platform" -> $SystemID, "warmups" -> warmups, "repeats" -> repeats, "threads" -> threads, "rows" -> rows|>, "JSON"], "\n"];
