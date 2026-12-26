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
found = First[Solve[Take[orders, {2, 3}] == 0, {c1, c2}]];
check["the first order is v11", zero[(c1 /. found) - v11]];
check["the second is v12^2/(e1 - e2) + v13^2/(e1 - e3)", zero[(c2 /. found) - v12^2/(e1 - e2) - v13^2/(e1 - e3)]];

(* two levels *)
lower = (1 + s b - Sqrt[(1 + s b)^2 + 4 s^2 v^2])/2;
check["two levels: the formula solves the matrix", zero[Det[{{0, s v}, {s v, 1 + s b}} - lower IdentityMatrix[2]]]];
check["they meet at -1/(b +- 2 I v)", Union[FullSimplify[s /. Solve[(1 + s b)^2 + 4 s^2 v^2 == 0, s]] - {-1/(b - 2 I v), -1/(b + 2 I v)} // FullSimplify] === {0} ||
    Union[FullSimplify[Reverse[s /. Solve[(1 + s b)^2 + 4 s^2 v^2 == 0, s]] - {-1/(b - 2 I v), -1/(b + 2 I v)}]] === {0}];
check["which is as far as 1/Sqrt[b^2 + 4 v^2]", zero[ComplexExpand[Abs[-1/(b + 2 I v)]] - 1/Sqrt[b^2 + 4 v^2]]];

(* x^4 on an oscillator, by Bender and Wu's way *)
benderWu[n_] := Module[{c = {1/2}, p = {1}, new, a, eq, sol},
  Do[
    new = Sum[a[j] x^(2 j), {j, 1, 2 k}];
    eq = -D[new, {x, 2}]/2 + x D[new, x] + x^4 p[[k]] - Sum[c[[j + 1]] p[[k - j + 1]], {j, 1, k - 1}] - a[0];
    sol = First[Solve[CoefficientList[eq, x^2] == 0 // Thread, Table[a[j], {j, 0, 2 k}]]];
    AppendTo[c, a[0] /. sol]; AppendTo[p, new /. sol], {k, n}];
  c];
check["x^4 on an oscillator: the first orders of Bender and Wu", benderWu[5] === {1/2, 3/4, -21/8, 333/16, -30885/128, 916731/256}];

(* a force on a particle in a box *)
wave[n_] := Sqrt[2/L] Sin[n Pi x/L];
part[k_] = Integrate[wave[1] x wave[2 k], {x, 0, L}, Assumptions -> Element[k, Integers] && k > 0 && L > 0]^2/((Pi^2/(2 m L^2)) (1 - 4 k^2));
check["a force on the lowest level of a box: -(15 - Pi^2)/(24 Pi^4) m F^2 L^4",
  Abs[NSum[part[k] /. {m -> 1, L -> 1}, {k, 1, Infinity}, WorkingPrecision -> 40, NSumTerms -> 60] + (15 - Pi^2)/(24 Pi^4)] < 10^-15];

(* a square root at r Exp[+-I phi]: the pattern of its coefficients, which `radius` looks for *)
r = 7/10; phi = 11/10;
root = N[CoefficientList[Normal[Series[Sqrt[1 - 2 t Cos[phi]/r + t^2/r^2], {t, 0, 200}]], t], 60];
scaled = Table[root[[k + 1]] k^(3/2) r^k, {k, 1, 200}];
check["near a square root the coefficients follow a rule of two terms, better and better",
  With[{off = Table[Abs[scaled[[k]] - 2 Cos[phi] scaled[[k - 1]] + scaled[[k - 2]]], {k, {40, 80, 160}}]}, off[[3]] < 10^-3 && Max[off[[2]]/off[[1]], off[[3]]/off[[2]]] < 1]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
