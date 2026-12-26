#!/usr/bin/env wolframscript
(* What docs/laser-amplifier.md states, once more in the Wolfram Language:
     wolframscript -file tests/symbolic/laser-amplifier.wls
   A second opinion on laser-amplifier.py. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];
$Assumptions = {a, b, z, n0, u, len, qq} \[Element] PositiveReals && a != b;

gg = Exp[(a - b) z]; ss = a/(a - b) (gg - 1);
gen = (1 - gg (1 - x)/(1 + ss (1 - x)))^n0/(1 + ss (1 - x));
check["the generating function solves the master equation", zero[D[gen, z] - (x - 1) (a x - b) D[gen, x] - a (x - 1) gen]];
first = Simplify[D[gen, x] /. x -> 1]; second = Simplify[D[gen, {x, 2}] /. x -> 1];
check["the mean is G n0 + S", zero[first - (gg n0 + ss)]];
check["the spread is n0 G (G - 1) (a + b)/(a - b) + S (S + 1)", zero[second + first - first^2 - (n0 gg (gg - 1) (a + b)/(a - b) + ss (ss + 1))]];
check["the noise figure is 2 - 1/G at the least", zero[(1 + 2 ss)/gg - (2 - 1/gg) - 2 b/(a - b) (1 - 1/gg)]];
out = Log[1 + Exp[len] (Exp[qq u] - 1)]/qq;
check["Frantz and Nodvik: each stretch gives as many photons as atoms fall in it", zero[qq D[out, len] - (1 - Exp[-qq out])]];
check["and it starts with the light that goes in", zero[(out /. len -> 0) - u]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
