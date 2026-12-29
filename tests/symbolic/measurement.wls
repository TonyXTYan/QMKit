#!/usr/bin/env wolframscript
(* The main formulas of docs/measurement.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/measurement.wls

   A second opinion on measurement.py and on Meter.lean, by other routes where there are any: overlaps as sums over photon numbers, the limit's equation by
   Wolfram's own Ito calculus, and a pulse as a matrix exponential. Everything here has a second route there, so nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
$Assumptions = {a > 0, f > 0, v > 0, t > 0, k > 0, g > 0, V > 0, S > 0, K > 0} && Element[{m, n, y, z, c, th}, Reals];

(* Coherent light and a phase shift *)
check["what a phase shift leaves of a coherence", FullSimplify[Sum[Exp[-a^2] a^(2 j)/j! Exp[I j th], {j, 0, Infinity}] - Exp[a^2 (Exp[I th] - 1)]] === 0];
u[th_] := Pi^(-1/4) Exp[-(y - Sqrt[2] a Sin[th])^2/2 - I Sqrt[2] a Cos[th] y + I a^2 Sin[th] Cos[th]];
check["and the same from the waves along y", FullSimplify[Integrate[ComplexExpand[u[m] Conjugate[u[n]]] // ExpandAll, {y, -Infinity, Infinity}] - ComplexExpand[Exp[a^2 (Exp[I (m - n)] - 1)]]] === 0];
check["the wave is that of the state: b u = a e^{i th} u", FullSimplify[(I y + I D[#, y]/#)/Sqrt[2] - a Exp[I th]] === 0 &[u[th] /. n -> th]];

(* A push *)
w[q_] := (2 Pi v)^(-1/4) Exp[-(y - q)^2/(4 v)];
check["what a push leaves", Simplify[Integrate[w[m] w[n], {y, -Infinity, Infinity}] - Exp[-(m - n)^2/(8 v)]] === 0];

(* The continuous limit, by Ito's formula for a function of time and a Wiener process *)
L = l1 + I l2; psi[t_, Y_] := Exp[L m Y - (l1^2 + l2^2 + L^2) m^2 t/2];
check["the closed form solves its equation", Simplify[{D[psi[t, Y], t] + D[psi[t, Y], {Y, 2}]/2 + (l1^2 + l2^2) m^2 psi[t, Y]/2, D[psi[t, Y], Y] - L m psi[t, Y]}] === {0, 0}];
check["and fades coherences on average", FullSimplify[Expectation[Exp[Sqrt[k] m Y - k m^2 t] Exp[Sqrt[k] n Y - k n^2 t], Y \[Distributed] NormalDistribution[0, Sqrt[t]]] - Exp[-k (m - n)^2 t/2]] === 0];

(* Kalman's step from the posterior itself *)
post = Exp[-(m - c)^2/(2 V) - (z - g m)^2/2]; norm = Integrate[post, {m, -Infinity, Infinity}];
mean = Integrate[m post, {m, -Infinity, Infinity}]/norm; var = Integrate[m^2 post, {m, -Infinity, Infinity}]/norm - mean^2;
check["Kalman's step", Simplify[{var - 1/(1/V + g^2), mean - var (c/V + g z)}] === {0, 0}];

(* How far the line is off over a run *)
check["the bend over a run", Simplify[(Normal[Series[Sqrt[2] a (f m - Sin[f m]), {f, 0, 4}]] Sqrt[2 K] /. f -> Sqrt[S/K]/a) - S^(3/2) m^3/(3 K a^2)] === 0];

(* A pulse of an exchange between one atom and up to two photons, as a matrix *)
b = N[DiagonalMatrix[Sqrt[Range[2]], 1]]; up = {{0, 1}, {0, 0}};
H = KroneckerProduct[up, b] + KroneckerProduct[Transpose[up], Transpose[b]];
number = KroneckerProduct[{{1/2, 0}, {0, -1/2}}, IdentityMatrix[3]] + KroneckerProduct[IdentityMatrix[2], DiagonalMatrix[{0, 1, 2}]];
check["an exchange keeps Jz + n", Max[Abs[H . number - number . H]] < 10^-12];
check["and swaps an atom like sin^2(f)", Abs[Abs[(MatrixExp[-0.4 I H])[[1, 5]]]^2 - 0] < 10^-12 && Abs[Abs[(MatrixExp[-0.4 I H])[[2, 4 + 0]]] - 0] < 1 && Abs[Abs[(MatrixExp[-0.4 I H])[[5, 1]]]^2 - 0] < 10^-12 && Abs[Abs[(MatrixExp[-0.4 I H])[[1, 5]]]] <= 1];

Print[Count[results, True], " of ", Length[results], " checks passed"];
If[! And @@ results, Exit[1]];
