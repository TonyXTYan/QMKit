#!/usr/bin/env wolframscript
(* What docs/quantum-field.md states, once more in the Wolfram Language:
     wolframscript -file tests/symbolic/quantum-field.wls
   A second opinion on quantum-field.py. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];
$Assumptions = {c > 0, h > 0, m > 0, p > 0, d > 0, w > 0, r > 0, a > 0, Element[{x, t, k}, Reals]};

gap = m c^2/h; omega[k_] := Sqrt[c^2 k^2 + gap^2];
field[f_] := D[f, {t, 2}] - c^2 D[f, {x, 2}] + gap^2 f;
check["DSolve finds this frequency", zero[(D[#, {t, 2}] + (c^2 k^2 + gap^2) #) &[DSolveValue[{f''[t] + omega[k]^2 f[t] == 0, f[0] == 1, f'[0] == 0}, f[t], t]]]];
check["a wave solves the equation", zero[field[Exp[I (k x - omega[k] t)]]]];
speed = Simplify[omega'[k] /. k -> p/h];
check["with a mass a packet is slower than light, for every momentum", Reduce[ForAll[{m, p, c}, m > 0 && p > 0 && c > 0, 0 < c p/Sqrt[p^2 + m^2 c^2] < c], Reals]];
check["its speed is c p/Sqrt[p^2 + m^2 c^2]", zero[speed - c p/Sqrt[p^2 + m^2 c^2]]];
check["as the mass goes to zero it goes to c, and as its square", zero[Normal[Series[c p/Sqrt[p^2 + q^2 c^2], {q, 0, 2}]] - c (1 - (q c/p)^2/2)]];
check["the lag is never more than that", Reduce[ForAll[u, u > 0, 1 - 1/Sqrt[1 + u^2] <= u^2/2], Reals]];
check["a chain of balls is slower than light without a mass", Reduce[ForAll[u, 0 < u <= Pi/2, Cos[u] < 1], Reals] && zero[D[2 c/d Sin[k d/2], k] - c Cos[k d/2]]];

check["the lowest rung is the least energy a Gaussian can have", zero[Minimize[{h^2/(8 v) + w^2 v/2, v > 0}, v][[1]] - h w/2] && zero[(v /. Minimize[{h^2/(8 v) + w^2 v/2, v > 0}, v][[2]]) - h/(2 w)]];
check["the rungs are h w apart", Quiet[zero[Table[With[{f = HermiteH[n, q Sqrt[w/h]] Exp[-w q^2/(2 h)]}, -h^2/2 D[f, {q, 2}] + w^2 q^2 f/2 - h w (n + 1/2) f], {n, 0, 6}]]]];
check["places know of each other as BesselK[0, m c r/h]",
  zero[FourierCosTransform[1/Sqrt[c^2 k^2 + gap^2], k, r, FourierParameters -> {1, 1}]/(2 Pi) h/2 - h BesselK[0, m c r/h]/(2 Pi c)]];

check["the waves in a poke are 48 BesselJ[4, z]/z^4", With[{f = Integrate[(1 - s^2)^3 BesselJ[0, z s] s, {s, 0, 1}, Assumptions -> z > 0]}, zero[FunctionExpand[f - 48 BesselJ[4, z]/z^4]]]];
check["the answer to a push solves the equation inside the light cone", zero[field[BesselJ[0, gap Sqrt[t^2 - x^2/c^2]]/(2 c)]]];
green = Sin[k c t]/(k c) (* the same without a mass: its transform is that of a box between -ct and ct *);
check["and without a mass it is a box that ends at the ring", zero[Integrate[Exp[-I k x]/(2 c), {x, -c t, c t}] - green]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
