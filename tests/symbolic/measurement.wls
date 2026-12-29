#!/usr/bin/env wolframscript
(* The main formulas of docs/measurement.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/measurement.wls
   measurement.py, lean/QMKitChecks/Meter.lean and the tests of the lab show the same by other routes, so nothing in QMKit rests on this file. *)

results = {};
check[what_, zero_] := With[{ok = AllTrue[Flatten[{zero} /. ConditionalExpression[value_, _] :> value], TrueQ[# == 0] &]}, AppendTo[results, ok]; Print[If[ok, "ok      ", "FAILED  "], what]];
$Assumptions = {a > 0, f > 0, v > 0, t > 0, k > 0, g > 0, var0 > 0, s > 0, p > 0} && Element[{m, n, y, z, c, th, l1, l2}, Reals];
(* The conditions that check leaves out are that the Gaussians fall off: v, t and 1/var0 + g^2 above zero, which they are. *)

(* Coherent light and a phase shift: the wave along y is Exp[-y^2/2 + line y + flat] / Pi^(1/4) *)
line[th_] := Sqrt[2] a (Sin[th] - I Cos[th]);
flat[th_] := -a^2 Sin[th]^2 + I a^2 Sin[th] Cos[th];
conjugate[x_] := x /. Complex[re_, im_] :> Complex[re, -im];
check["the wave is that of the state: b u = a e^{i th} u", FullSimplify[(I y + I (line[th] - y))/Sqrt[2] - a Exp[I th]]];
check["what a phase shift leaves of a coherence, as a sum over photons", FullSimplify[Sum[Exp[-a^2] a^(2 j)/j! Exp[I j th], {j, 0, Infinity}] - Exp[a^2 (Exp[I th] - 1)]]];
check["the integral of a Gaussian", Integrate[Exp[-y^2 + q y], {y, -Infinity, Infinity}]/Sqrt[Pi] - Exp[q^2/4]];
check["and with it the same from the waves", FullSimplify[TrigToExp[ExpandAll[(line[m] + conjugate[line[n]])^2/4 + flat[m] + conjugate[flat[n]] - a^2 (Exp[I (m - n)] - 1)]]]];

(* A push *)
check["what a push leaves", Simplify[(2 Pi v)^(-1/2) Integrate[Exp[-(y - m)^2/(4 v) - (y - n)^2/(4 v)], {y, -Infinity, Infinity}] - Exp[-(m - n)^2/(8 v)]]];

(* The continuous limit, by Ito's rule for a function of the time and of the current *)
jump = l1 + I l2;
psi = Exp[jump m y - (l1^2 + l2^2 + jump^2) m^2 t/2];
check["the closed form solves its equation", Simplify[{D[psi, t] + D[psi, {y, 2}]/2 + (l1^2 + l2^2) m^2 psi/2, D[psi, y] - jump m psi}]];
check["and fades coherences on average", FullSimplify[Integrate[Exp[Sqrt[k] (m + n) y - k (m^2 + n^2) t - y^2/(2 t)], {y, -Infinity, Infinity}]/Sqrt[2 Pi t] - Exp[-k (m - n)^2 t/2]]];

(* Kalman's step, from guess and reading themselves *)
post = Exp[-(m - c)^2/(2 var0) - (z - g m)^2/2];
norm = Integrate[post, {m, -Infinity, Infinity}];
mean = Integrate[m post, {m, -Infinity, Infinity}]/norm;
var = Integrate[m^2 post, {m, -Infinity, Infinity}]/norm - mean^2;
check["Kalman's step", Simplify[{var - 1/(1/var0 + g^2), mean - var (c/var0 + g z)}]];

(* How far a run of p pulses is off the straight line, for a strength s = p a^2 f^2 *)
check["the bend over a run", Simplify[PowerExpand[(Normal[Series[Sqrt[2] a (f m - Sin[f m]), {f, 0, 4}]] Sqrt[2 p] /. f -> Sqrt[s/p]/a) - s^(3/2) m^3/(3 p a^2)]]];

(* From pulses to the limit, as lean/QMKitChecks/MeterLimit.lean proves it. First the light: it turns as Exp[I th n] with n = (y^2 - D[#, {y, 2}] - 1)/2 *)
turned = Exp[-y^2/2 + line[th] y + flat[th]];
check["the wave turns with all of its phase", Simplify[TrigToExp[Expand[(D[turned, th] - I (y^2 turned - D[turned, {y, 2}] - turned)/2)/turned]]]];
error = Sqrt[2] a y (Sin[th] - th) - p a^2 (Sin[th]^2 - th^2) + I (p a^2 (Sin[th] Cos[th] - th) + Sqrt[2] a y (1 - Cos[th]));
check["p exact pulses whose readings add up to y are the limit times Exp[error]", Expand[(line[th] - line[0]) y + p (flat[th] - flat[0]) - (I p a^2 th + a th Sqrt[2] y - (a th)^2 p) - error]];
check["light that is lost", Simplify[Normal[Series[p s a^2 (Cos[th] - 1) + p s a^2 th^2/2, {th, 0, 5}]] - s (p a^2 th^2)^2/(24 p a^2)]];

(* The stochastic master equation for three levels, by Ito's rule with dY = 2 l1 <J> dt + dW. s is the rate of what nobody reads *)
total[j_] := Sum[mm[i]^j pp[i] Exp[2 l1 mm[i] y - 2 l1^2 mm[i]^2 t], {i, 3}];
{left, right} = {(l1 + I l2) mm[1], (l1 - I l2) mm[2]};
rho = Exp[(left + right) y - ((l1^2 + l2^2) (mm[1]^2 + mm[2]^2) + left^2 + right^2 + s (mm[1] - mm[2])^2) t/2]/total[0];
check["what dW does", Together[D[Log[rho] // PowerExpand, y] - (left + right - 2 l1 total[1]/total[0])]];
check["what is left for dt", Together[Expand[Simplify[(D[rho, t] + D[rho, {y, 2}]/2 + 2 l1 total[1]/total[0] D[rho, y])/rho] + (l1^2 + l2^2 + s) (mm[1] - mm[2])^2/2]]];

(* The grid: a sum in steps st over a Gaussian of width wd around cc, by Jacobi's theta function, whose two forms are Poisson's sum *)
check["a sum in steps over a Gaussian", Quiet[Table[Chop[N[st Sum[Exp[-(st j - cc)^2/wd], {j, -60, 60}] - Sqrt[Pi wd] EllipticTheta[3, Pi cc/st, Exp[-Pi^2 wd/st^2]], 30], 10^-15], {st, {7/5, 1/2}}, {wd, {1, 1/2}}, {cc, {1/50, 1/3}}], N::meprec]];

(* An exchange between one atom and up to two photons, as a matrix: left with 0, 1, 2 photons, then right *)
b = N[DiagonalMatrix[Sqrt[Range[2]], 1]];
up = {{0, 1}, {0, 0}};
h = KroneckerProduct[up, b] + KroneckerProduct[Transpose[up], Transpose[b]];
number = KroneckerProduct[{{1/2, 0}, {0, -1/2}}, IdentityMatrix[3]] + KroneckerProduct[IdentityMatrix[2], DiagonalMatrix[{0, 1, 2}]];
pulse = MatrixExp[-0.4 I h];
check["an exchange keeps Jz + n", Chop[Max[Abs[h . number - number . h]]]];
check["and moves an atom with the amplitude sin(f Sqrt[n])", Chop[{Abs[pulse[[1, 5]]] - Sin[0.4], Abs[pulse[[2, 6]]] - Sin[0.4 Sqrt[2]]}]];

Print[Count[results, True], " of ", Length[results], " checks passed"];
If[! And @@ results, Exit[1]];
