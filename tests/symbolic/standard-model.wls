#!/usr/bin/env wolframscript
(* The formulas that the Standard Model lab is held against, derived in the Wolfram Language:
     wolframscript -file tests/symbolic/standard-model.wls

   A second opinion on standard-model.py and on the textbook formulas in tests/js/demos/standard-model.test.mjs, with traces that stay symbolic. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];

(* Matrices of Dirac and Pauli, and a trace for Sum |M|^2. Momenta have the metric + - - -. *)
g[0] = KroneckerProduct[PauliMatrix[3], IdentityMatrix[2]];
Do[g[k] = KroneckerProduct[I PauliMatrix[2], PauliMatrix[k]], {k, 3}];
one = IdentityMatrix[4]; eta = DiagonalMatrix[{1, -1, -1, -1}];
low[m_] := eta[[m + 1, m + 1]]; dot[a_, b_] := a . eta . b;
slash[p_] := Sum[low[m] p[[m + 1]] g[m], {m, 0, 3}];

(* Massless momenta about their common middle, energy 1 each. *)
p1 = {1, 0, 0, 1}; p2 = {1, 0, 0, -1}; p3 = {1, Sin[th], 0, Cos[th]}; p4 = {1, -Sin[th], 0, -Cos[th]};
s = dot[p1 + p2, p1 + p2]; t = Simplify[dot[p1 - p3, p1 - p3]]; u = Simplify[dot[p1 - p4, p1 - p4]];
sq[a_, b_, c_, d_] := Sum[low[m] low[n] Tr[slash[a] . g[m] . slash[b] . g[n]] Tr[slash[c] . g[m] . slash[d] . g[n]], {m, 0, 3}, {n, 0, 3}];
cross = Sum[low[m] low[n] Tr[slash[p3] . g[m] . slash[p1] . g[n] . slash[p2] . g[m] . slash[p4] . g[n]], {m, 0, 3}, {n, 0, 3}];
check["muon pairs: Sum |M|^2/4 = 2 e^4 (t^2 + u^2)/s^2", zero[sq[p2, p1, p3, p4]/(4 s^2) - 2 (t^2 + u^2)/s^2]];
check["electron pairs: 2 e^4 ((s^2 + u^2)/t^2 + 2 u^2/(s t) + (t^2 + u^2)/s^2)",
  zero[(sq[p2, p1, p3, p4]/s^2 + sq[p3, p1, p2, p4]/t^2 - 2 cross/(s t))/4 - 2 ((s^2 + u^2)/t^2 + 2 u^2/(s t) + (t^2 + u^2)/s^2)]];

(* Light on an electron at rest of mass 1, light of energy k. *)
kk = 1/(1/k + 1 - Cos[th]); q = {1, 0, 0, 0}; k1 = {k, 0, 0, k}; k2 = kk {1, Sin[th], 0, Cos[th]}; q2 = q + k1 - k2;
amp[m_, n_] := g[n] . (slash[q + k1] + one) . g[m]/(2 dot[q, k1]) - g[m] . (slash[q - k2] + one) . g[n]/(2 dot[q, k2]);
back[m_, n_] := g[m] . (slash[q + k1] + one) . g[n]/(2 dot[q, k1]) - g[n] . (slash[q - k2] + one) . g[m]/(2 dot[q, k2]);
compton = Sum[low[m] low[n] Tr[(slash[q2] + one) . amp[m, n] . (slash[q] + one) . back[m, n]], {m, 0, 3}, {n, 0, 3}]/4;
check["light on an electron: 2 e^4 (k'/k + k/k' - sin^2), which is Klein and Nishina's formula", zero[compton - 2 (kk/k + k/kk - Sin[th]^2)]];
check["and Thomson's 8 Pi/3 for soft light", zero[2 Pi Integrate[(1 + c^2)/2, {c, -1, 1}] - 8 Pi/3]];

(* Colours, from the matrices of Gell-Mann. *)
l = {{{0, 1, 0}, {1, 0, 0}, {0, 0, 0}}, {{0, -I, 0}, {I, 0, 0}, {0, 0, 0}}, {{1, 0, 0}, {0, -1, 0}, {0, 0, 0}}, {{0, 0, 1}, {0, 0, 0}, {1, 0, 0}}, {{0, 0, -I}, {0, 0, 0}, {I, 0, 0}},
    {{0, 0, 0}, {0, 0, 1}, {0, 1, 0}}, {{0, 0, 0}, {0, 0, -I}, {0, I, 0}}, DiagonalMatrix[{1, 1, -2}]/Sqrt[3]}/2;
f = Table[-2 I Tr[(l[[a]] . l[[b]] - l[[b]] . l[[a]]) . l[[c]]], {a, 8}, {b, 8}, {c, 8}];
check["quarks and gluons: the colour sums 16/3, -2/3 and 12",
  zero[{Sum[Tr[l[[a]] . l[[b]] . l[[b]] . l[[a]]], {a, 8}, {b, 8}] - 16/3, Sum[Tr[l[[a]] . l[[b]] . l[[a]] . l[[b]]], {a, 8}, {b, 8}] + 2/3,
    Sum[f[[a, b, c]] f[[a, b, d]] Tr[l[[c]] . l[[d]]], {a, 8}, {b, 8}, {c, 8}, {d, 8}] - 12}]];

(* Loops and the couplings that run. *)
check["a loop of heavy pairs starts as alpha Q^2/(15 Pi m^2) (1 - 3 Q^2/(28 m^2))",
  zero[Normal[Series[2 Integrate[Normal[Series[x (1 - x) Log[1 + x (1 - x) z], {z, 0, 2}]], {x, 0, 1}], {z, 0, 2}]] - z/15 (1 - 3 z/28)]];
check["Schwinger's integral is 1", zero[Integrate[2 x/(1 - x), {x, 0, 1}, {y, 0, 1 - x}] - 1]];
check["the triangle of heavy matter tends to 4/3", zero[4 Integrate[1 - 4 x y, {x, 0, 1}, {y, 0, 1 - x}] - 4/3]];
check["two loops of the strong coupling", zero[D[1/a + c Log[c a/(1 + c a)], a] + 1/(a^2 (1 + c a))]];

If[AllTrue[results, TrueQ], Print[Length[results], " checks"], Exit[1]]
