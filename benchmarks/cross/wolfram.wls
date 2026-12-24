#!/usr/bin/env wolframscript
(* Runner of tools/bench.py for the Wolfram paclet:  wolframscript -file wolfram.wls cases.txt repeats warmups min_ms *)
$Messages = {OutputStream["stderr", 2]};
PacletDirectoryLoad[FileNameJoin[{ParentDirectory[DirectoryName[ExpandFileName[$InputFileName]], 2], "wolfram"}]];
Needs["QMKit`"];
fail[why__] := (WriteString["stderr", why, "\n"]; Exit[1]);

(* The kernel on Apple silicon has no MKL: its linear algebra is Apple's, which the tool holds to one thread by VECLIB_MAXIMUM_THREADS. *)
SetSystemOptions["ParallelOptions" -> (# -> 1 & /@ Intersection[{"ParallelThreadNumber", "MKLThreadNumber"}, Keys["ParallelOptions" /. SystemOptions["ParallelOptions"]]])];

{path, repeats, warmups, minMs} = MapAt[ToExpression, $ScriptCommandLine[[2 ;; 5]], {{2}, {3}, {4}}];

batch[run_, calls_] := 1000. First[AbsoluteTiming[Do[run[], {calls}]]]/calls;     (* milliseconds that one of so many calls takes *)
measure[run_] := Module[{calls = 1},
  batch[run, 1];
  Do[calls = Max[1, Ceiling[minMs/Max[batch[run, calls], 10.^-6]]], {warmups + 1}];   (* each a better guess of how many calls last minMs *)
  {calls, Table[batch[run, calls], {repeats}], run[]}];

gaussian[x_, t_, sigma_, x0_, k_] := With[{z = 1. + I t/(2 sigma^2)},
  (2 Pi sigma^2)^(-1/4.)/Sqrt[z] Exp[-(x - x0 - k t)^2/(4 sigma^2 z) + I k (x - x0 - k t/2)]];
waveCheck[exact_, cell_] := Function[psi, <|"l2" -> Sqrt[Total[Abs[psi - exact]^2, Infinity] cell], "norm" -> Total[Abs[psi]^2, Infinity] cell|>];
levelCheck[continuum_] := Function[out, <|"energy0" -> First[out["energies"]], "rel" -> Max[Abs[out["energies"]/continuum - 1]]|>];

(* Each gives what is timed and what is said of its answer. *)
open["free1d", s_] := Module[{grid = GridPeriodic[s["n"], 32], V = ConstantArray[0., s["n"]], at},
  at[t_] := gaussian[grid["x"], t, 0.6, -4, 5];
  With[{psi0 = at[0], dt = s["dt"], steps = s["steps"]}, {Function[Null, Evolve1DSplitStep[grid, V, dt]["step", psi0, steps]], waveCheck[at[dt steps], grid["dx"]]}]];
open["harmonic1d", s_] := Module[{grid = GridPeriodic[s["n"], 20], x}, x = grid["x"];
  With[{V = x^2/2, psi0 = Pi^(-1/4.) Exp[-x^2/2] + 0. I, dt = s["dt"], steps = s["steps"]},
    {Function[Null, Evolve1DSplitStep[grid, V, dt]["step", psi0, steps]], waveCheck[psi0 Exp[-I dt steps/2.], grid["dx"]]}]];
open["free2d", s_] := Module[{grid = Grid2DPeriodic[s["n"], 24], V = ConstantArray[0., {s["n"], s["n"]}], at},
  at[t_] := KroneckerProduct[gaussian[grid["x"], t, 0.7, -3, 2], gaussian[grid["y"], t, 0.8, 1, -1]];
  With[{psi0 = at[0], dt = s["dt"], steps = s["steps"]}, {Function[Null, Evolve2DSplitStep[grid, V, dt]["step", psi0, steps]], waveCheck[at[dt steps], grid["dA"]]}]];
open["eigen1d", s_] := With[{grid = GridDirichlet[s["n"], 0, 1], V = ConstantArray[0., s["n"]], count = s["count"]},
  {Function[Null, Solve1DEigen[V, grid, "count" -> count]], levelCheck[N[(Pi Range[count])^2/2]]}];
open["eigen2d", s_] := With[{grid = Grid2DPeriodic[s["n"], {3, 2}], V = ConstantArray[0., {s["n"], s["n"]}], count = s["count"], j = N[Pi Range[s["n"] - 1]]},
  {Function[Null, Solve2DEigen[V, grid, "count" -> count]], levelCheck[Take[Sort[Flatten[Outer[Plus, (j/3)^2/2, (j/2)^2/2]]], count]]}];
open["barrier", s_] := Module[{width = s["width"], each = PadRight[{}, s["energies"], {0.2, 0.8, 1., 1. + 10.^-10, 1.2, 4.}], right},
  right[e_] := If[e === 1., 1/(1 + width^2/2), With[{w = Sqrt[2 Abs[e - 1]] width}, 1/(1 + If[e < 1, Sinh[w], Sin[w]]^2/(4 e Abs[e - 1]))]];
  {Function[Null, With[{thing = ScatterPiecewise[{0, width}, {0, 1, 0}]}, With[{shot = thing["solve", #]}, {shot["T"], shot["R"]}] & /@ each]],
    Function[out, <|"T" -> out[[-1, 1]], "max_abs" -> Max[Abs[out[[All, 1]] - right /@ each]], "flux" -> Max[Abs[Total[out, {2}] - 1]]|>]}];
open["bragg", s_] := {Function[Null, BraggPulse[s["order"], N[s["rabi"]], s["width"], "square", "step" -> s["step"]]["amplitudes", s["offset"]]],
  Function[out, <|"transfer" -> Abs[First[Pick[out["psi"], out["orders"], s["order"]]]]^2|>]};
fluidStart[n_] := fluidStart[n] = Module[{grid = Grid2DPeriodic[n, n], gas, V, side = 0.89 n, place, vortices},
  gas = FluidGas[grid]; V = FluidBox[grid, side, 5];
  place[i_, by_] := (Mod[(i + 0.5) by, 1] - 0.5) 0.9 side;
  vortices = Table[<|"x" -> place[i, 0.7548776662466927], "y" -> place[i, 0.5698402909980532], "sign" -> If[OddQ[i], 1, -1]|>, {i, 0, 47}];
  {grid, gas, V, gas["settle", gas["imprint", gas["settle", Sqrt[Clip[1 - V, {0, Infinity}]], V, 4], vortices, side], V, 2]}];
open["fluid", s_] := Module[{grid, gas, V, psi}, {grid, gas, V, psi} = fluidStart[s["n"]];
  With[{dt = s["dt"], steps = s["steps"]}, {Function[Null, Evolve2DSplitStep[grid, V, dt, "g" -> 1]["step", psi, steps]],
    Function[out, <|"energy" -> gas["energy", out, V], "norm" -> grid["dA"] Total[Abs[out]^2, 2]|>]}]];
open["spectra", s_] := With[{gas = fluidStart[s["n"]][[2]], later = First[open["fluid", s]][]},
  {Function[Null, gas["spectra", later]], Function[out, <|"sound" -> Total[out["sound"]], "vortical" -> Total[out["vortical"]], "rings" -> Length[out["k"]]|>]}];

number[text_] := If[StringMatchQ[text, NumberString ~~ ("" | (("e" | "E") ~~ __))], ToExpression[StringReplace[text, "e" | "E" -> "*^"]], text];
rows = MapIndexed[Function[{line, at}, Module[{words = StringSplit[line], made, calls, samples, out, said},
  If[words === {}, Return[Nothing, Module]];
  made = open[First[words], Association[(#1 -> number[#2]) & @@@ StringSplit[Rest[words], "="]]];
  If[Head[made] === open, Return[Nothing, Module]];                   (* a case that the paclet does not have *)
  {calls, samples, out} = measure[First[made]];
  said = N[Last[made][out]];
  If[Not[VectorQ[Values[said], NumberQ]], fail["not a number: ", line, " gave ", ToString[Short[said]]]];
  <|"line" -> First[at] - 1, "calls" -> calls, "samples_ms" -> samples, "check" -> said|>]], StringSplit[Import[path, "Text"], "\n"]];
WriteString["stdout", ExportString[<|"runtime" -> "Wolfram " <> First[StringSplit[$Version]], "rows" -> rows|>, "JSON", "Compact" -> True], "\n"];
