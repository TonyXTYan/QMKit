#!/usr/bin/env wolframscript
(* What docs/perturbation.md states, once more in the Wolfram Language:
     wolframscript -file tests/symbolic/perturb.wls
   A second opinion on perturb.py. Nothing in QMKit rests on Wolfram. hbar is 1. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];
$Assumptions = Element[{s, b, v, x}, Reals] && v > 0 && m > 0 && L > 0 && F > 0;

(* any three levels: the root of the characteristic polynomial that starts at e1, as a series *)
ham = {{e1 + s v11, s v12, s v13}, {s v12, e2 + s v22, s v23}, {s v13, s v23, e3 + s v33}};
try = e1 + c1 s + c2 s^2;
orders = CoefficientList[Normal[Series[Det[ham - try IdentityMatrix[3]], {s, 0, 2}]], s];
found = First[Solve[Thread[Take[orders, {2, 3}] == 0], {c1, c2}]];
check["the first order is v11", zero[(c1 /. found) - v11]];
check["the second is v12^2/(e1 - e2) + v13^2/(e1 - e3)", zero[(c2 /. found) - v12^2/(e1 - e2) - v13^2/(e1 - e3)]];

(* two levels *)
lower = (1 + s b - Sqrt[(1 + s b)^2 + 4 s^2 v^2])/2;
check["two levels: the formula solves the matrix", zero[Det[{{0, s v}, {s v, 1 + s b}} - lower IdentityMatrix[2]]]];
check["they meet at -1/(b +- 2 I v)", AllTrue[{1, -1}, Function[way, Simplify[(1 + s b)^2 + 4 s^2 v^2 /. s -> -1/(b + 2 I way v)] === 0]]];
check["which is as far as 1/Sqrt[b^2 + 4 v^2]", zero[ComplexExpand[Abs[-1/(b + 2 I v)]] - 1/Sqrt[b^2 + 4 v^2]]];

(* x^4 on an oscillator, by Bender and Wu's way *)
benderWu[n_] := Module[{c = {1/2}, p = {1}, new, a, eq, sol},
  Do[
    new = Sum[a[j] x^(2 j), {j, 1, 2 k}];
    eq = Expand[-D[new, {x, 2}]/2 + x D[new, x] + x^4 p[[k]] - Sum[c[[j + 1]] p[[k - j + 1]], {j, 1, k - 1}] - a[0]];
    sol = First[Solve[Thread[Table[Coefficient[eq, x, 2 j], {j, 0, 2 k}] == 0], Table[a[j], {j, 0, 2 k}]]];
    AppendTo[c, a[0] /. sol]; AppendTo[p, new /. sol], {k, n}];
  c];
check["x^4 on an oscillator: the first orders of Bender and Wu", benderWu[5] === {1/2, 3/4, -21/8, 333/16, -30885/128, 916731/256}];

(* a force on a particle in a box *)
wave[n_] := Sqrt[2/L] Sin[n Pi x/L];
check["a force mixes the lowest state of a box with the k-th by -(8 k L/Pi^2)/(k^2 - 1)^2 for an even k, and not for an odd one",
  Table[Integrate[wave[1] x wave[k], {x, 0, L}], {k, 2, 7}] === Table[If[EvenQ[k], -8 k L/(Pi^2 (k^2 - 1)^2), 0], {k, 2, 7}]];
check["and so lowers it by (15 - Pi^2)/(24 Pi^4) m F^2 L^4",
  Abs[NSum[(16 k/(Pi^2 (4 k^2 - 1)^2))^2/((Pi^2/2) (1 - 4 k^2)), {k, 1, Infinity}, WorkingPrecision -> 40, NSumTerms -> 60] + (15 - Pi^2)/(24 Pi^4)] < 10^-15];

(* a square root at r Exp[+-I phi]: the pattern of its coefficients, which `radius` looks for *)
phi = 11/10; (* Sqrt[1 - 2 t Cos[phi] + t^2] = Sum[GegenbauerC[k, -1/2, Cos[phi]] t^k] *)
scaled = Table[k^(3/2) GegenbauerC[k, -1/2, N[Cos[phi], 60]], {k, 1, 160}];
check["near a square root the coefficients follow a rule of two terms, better and better",
  With[{off = Table[Abs[scaled[[k]] - 2 Cos[phi] scaled[[k - 1]] + scaled[[k - 2]]], {k, {40, 80, 160}}]}, OrderedQ[Reverse[off]] && off[[3]] < 1/50]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
