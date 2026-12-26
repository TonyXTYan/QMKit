#!/usr/bin/env wolframscript
(* What docs/laser.md states, once more in the Wolfram Language:
     wolframscript -file tests/symbolic/laser.wls
   A second opinion on laser.py. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];
$Assumptions = 0 < r < 1 && Element[{a, b, al, s, p, m, th, t1, t2, w}, Reals] &&
  And @@ Thread[{tau, taux, nu, c, S, rate, lam, wm, wp, ang, L, R1, R2, z0, delta, x, u, SS, aa, sig, siga, life, N0, pumped, phi, g, len, dnu, gam, rho, se, sa, X, rp, st, tl, rc} > 0];

(* A facet and a mirror outside. *)
whole = r + (1 - r^2) z Sum[(-r z)^n, {n, 0, Infinity}];
check["all bounces between a facet and a mirror add up to (r + z)/(1 + r z)", zero[whole - (r + z)/(1 + r z)]];
dd = z (1 - r^2)/((r + z) (1 + r z));
check["a small change of ln z changes its logarithm by D as much", zero[z D[Log[(r + z)/(1 + r z)], z] - dd]];
check["1 - |r'|^2 = (1 - r^2)(1 - |z|^2)/|1 + r z|^2", zero[ComplexExpand[Abs[1 + r (a + I b)]^2 - Abs[r + a + I b]^2] - (1 - r^2) (1 - a^2 - b^2)]];

(* The phase of a round trip, with D = p + I m and s the slope of ln|z|. *)
slope = 2 Pi tau + ComplexExpand[Im[(p + I m) (2 Pi I taux + s)]] + al ComplexExpand[Re[(p + I m) (2 Pi I taux + s)]];
ff = 1 + (taux (p - al m) + s/(2 Pi) (m + al p))/tau;
check["a mode follows the chip F times as slowly", zero[slope - 2 Pi tau ff]];
check["and the way outside with -(2 nu/c)(Re D - al Im D)/(tau F)",
  zero[-(ComplexExpand[Im[(p + I m) I 4 Pi nu/c]] + al ComplexExpand[Re[(p + I m) I 4 Pi nu/c]])/slope + 2 nu/c (p - al m)/(tau ff)]];
kick = Sin[th]/Sqrt[S] - al/(2 S) 2 Sqrt[S] Cos[th];
check["photons by chance spread the phase by (1 + al^2)/(2 S) each", zero[Integrate[kick^2, {th, 0, 2 Pi}]/(2 Pi) - (1 + al^2)/(2 S)]];

(* Lining up, and the grating. *)
over = Integrate[Exp[-2 y^2/wm^2] Cos[2 Pi ang y/lam], {y, -Infinity, Infinity}]/Integrate[Exp[-2 y^2/wm^2], {y, -Infinity, Infinity}];
check["a beam turned by an angle keeps Exp[-(Pi w ang/lam)^2] of itself", zero[over^2 - Exp[-(Pi wm ang/lam)^2]]];
check["a grating turns another colour by 1/(d Cos[th]) for each lam", zero[FullSimplify[(D[ArcSin[l/d - Sin[th]], l] /. l -> 2 d Sin[th]) - 1/(d Cos[th]), 0 < th < Pi/2 && d > 0]]];

(* A beam between two mirrors. *)
free[l_] := {{1, l}, {0, 1}};
bounce[rr_] := {{1, 0}, {-2/rr, 1}};
{g1, g2} = {1 - L/R1, 1 - L/R2};
first = bounce[R1] . free[L] . bounce[R2] . free[L];
half = Tr[first]/2;
check["half the trace of a round trip is 2 g1 g2 - 1", zero[{half - (2 g1 g2 - 1), Det[first] - 1}]];
w4[mm_] := (lam/Pi)^2 mm[[1, 2]]^2/(1 - half^2);
check["the radius on the first mirror: w^4 = (lam L/Pi)^2 g2/(g1 (1 - g1 g2))", zero[w4[first] - (lam L/Pi)^2 g2/(g1 (1 - g1 g2))]];
at = free[z0] . bounce[R1] . free[L] . bounce[R2] . free[L - z0];
zr2 = L^2 g1 g2 (1 - g1 g2)/(g1 + g2 - 2 g1 g2)^2;
zw = L g2 (1 - g1)/(g1 + g2 - 2 g1 g2);
check["and between them w^2 = (lam/Pi)(zR + (z - zw)^2/zR)", zero[w4[at] - (lam/Pi)^2 (zr2 + (z0 - zw)^2)^2/zr2]];
line[q_] := R1 t1 + (q - R1) (R2 t2 - R1 t1)/(L - R2 - R1);
check["turned mirrors: the line through both centres of curvature", zero[{line[0] - L (g2 t1 + t2)/(1 - g1 g2), line[L] - L (t1 + g1 t2)/(1 - g1 g2)}]];
ray = {line[0], (line[L] - line[0])/L};
check["and that ray comes back to itself", zero[bounce[R1] . free[L] . (bounce[R2] . free[L] . ray + {0, 2 t2}) + {0, 2 t1} - ray]];

(* Pump, beam and crystal. *)
up = n2 /. First[Solve[pumped - n2/life - (sig n2 - siga N0) phi == 0, n2]];
check["pumped gain and own loss saturate alike", zero[sig up - siga N0 - (sig pumped life - siga N0)/(1 + sig life phi)]];
check["a weak beam finds a/(1 + a), and an evenly filled crystal takes Log[1 + S]/S", zero[{aa Integrate[u^aa, {u, 0, 1}] - aa/(1 + aa), Integrate[1/(1 + SS u), {u, 0, 1}] - Log[1 + SS]/SS}]];
gauss = Integrate[2/(Pi wm^2) Exp[-2 q^2/wm^2] 2/(Pi wp^2) Exp[-2 q^2/wp^2] 2 Pi q, {q, 0, Infinity}];
check["which is 2/(Pi (w^2 + wp^2)) for two round beams", zero[gauss - 2/(Pi (wm^2 + wp^2))]];
two[h_] := Integrate[Exp[-2 y^2/wm^2 - 2 (y - h)^2/wp^2], {y, -Infinity, Infinity}];
check["beside the pumped spot Exp[-2 delta^2/(w^2 + wp^2)] as much", zero[two[delta]/two[0] - Exp[-2 delta^2/(wm^2 + wp^2)]]];
check["the integral with u^a against the one over the radius, at a = 1/4 and 9 and S = 5",
  AllTrue[{1/4, 9}, Function[a0, Abs[NIntegrate[2/Pi Exp[-2 q^2] 2 a0/Pi Exp[-2 a0 q^2]/(1 + 5 Exp[-2 q^2]) 2 Pi q, {q, 0, 8}]/(2/Pi a0 NIntegrate[v^a0/(1 + 5 v), {v, 0, 1}]) - 1] < 10^-6]]];

(* Switching on. *)
rest = {xx -> 1, ss -> rp - 1};
jac = D[{(rp - xx - (1 + st (xx - 1)) ss)/life, ss st (xx - 1)/tl}, {{xx, ss}}] /. rest;
check["small swings go as Exp[-g t] Cos[omega t], g = (1 + b (r - 1))/2 tau", zero[CharacteristicPolynomial[jac, l] - ((l + (1 + st (rp - 1))/(2 life))^2 + st (rp - 1)/(life tl) - ((1 + st (rp - 1))/(2 life))^2)]];

(* A fibre. *)
born = 2 dnu gam rho se X;
grow = f[len] /. First[DSolve[{f'[q] == g f[q] + born, f[0] == 0}, f, q]];
check["light by chance from an even fibre is 2 nsp dnu (G - 1)", zero[(grow - 2 dnu se X/((se + sa) X - sa) (Exp[g len] - 1)) /. g -> gam rho ((se + sa) X - sa)]];
check["a share 1 - Exp[-2 rc^2/w^2] in the core has Pi w^2 = 2 A/Log[1/(1 - share)]", zero[Pi wm^2 - 2 Pi rc^2/Log[1/Exp[-2 rc^2/wm^2]]]];

(* Olivero and Longbothum's width of a Voigt profile. *)
wide[lo_, si_] := 2 q /. FindRoot[PDF[VoigtDistribution[lo/2, si], q] == PDF[VoigtDistribution[lo/2, si], 0]/2, {q, lo/2 + si}];
told[lo_, si_] := 0.5346 lo + Sqrt[0.2166 lo^2 + 8 Log[2] si^2];
check["the width of a Voigt profile is told within 0.03 %", AllTrue[{0.01, 0.1, 0.2, 0.35, 0.5, 1, 2, 10}, Abs[told[1, #]/wide[1, #] - 1] < 0.0003 &]];

(* Pulses. *)
burst = life/(st tl) (g - x - Log[g/x]);
check["a giant pulse goes with the gain as the rate equations say", zero[D[burst, x] - ((x - 1)/tl)/(-st x/life)]];
arch = Sech[p/L]^(1 + I b);
check["Sech^(1 + I b) bends by ((1 + I b)^2 - (1 + I b)(2 + I b) Sech^2)/T^2", zero[D[arch, {p, 2}]/arch - ((1 + I b)^2 - (1 + I b) (2 + I b) Sech[p/L]^2)/L^2]];
power[w0_, b0_] := Abs[NIntegrate[Sech[q]^(1 + I b0) Exp[I w0 q], {q, -40, 40}, MaxRecursion -> 20]]^2;
check["its spectrum goes as 1/(Cosh[Pi w] + Cosh[Pi b])", AllTrue[{{0.7, 0}, {1.3, -0.8}, {3, -2}}, Abs[power @@ #/power[0, #[[2]]] (Cosh[Pi #[[1]]] + Cosh[Pi #[[2]]])/(1 + Cosh[Pi #[[2]]]) - 1] < 10^-6 &]];

(* A crystal that doubles a focused beam. *)
check["the two halves of a crystal give 2 (Cos[m t] + t Sin[m t])/(1 + t^2)", TrueQ[FullSimplify[ComplexExpand[Exp[I mm tt]/(1 + I tt) + Exp[-I mm tt]/(1 - I tt)] == 2 (Cos[mm tt] + tt Sin[mm tt])/(1 + tt^2), {mm, tt} \[Element] Reals]]];
kleinman[a_?NumericQ, b_?NumericQ] := Abs[NIntegrate[Exp[I b y]/(1 + I y), {y, -a, a}, MaxRecursion -> 20]]^2/(4 a);
most = FindMaximum[kleinman[aa, bb], {aa, 2.8}, {bb, 0.57}, AccuracyGoal -> 5, PrecisionGoal -> 5];
check["Boyd and Kleinman's h is at most 1.068, at 2.84 and 0.573", Abs[most[[1]] - 1.0677] < 10^-4 && Abs[(aa /. most[[2]]) - 2.84] < 0.01 && Abs[(bb /. most[[2]]) - 0.573] < 0.002];
check["a round beam that is used up", AllTrue[{0.2, 1, 5}, Abs[NIntegrate[2 k Tanh[k]^2, {k, 0, #}] - (#^2 - 2 # Tanh[#] + 2 Log[Cosh[#]])] < 10^-7 &]];
check["two pulses Sech^2 have 3 (x Coth[x] - 1)/Sinh[x]^2 in common", AllTrue[{0.3, 1., 4.}, Abs[NIntegrate[Sech[y]^2 Sech[y + #]^2, {y, -40, 40}]/(4/3) - 3 (# Coth[#] - 1)/Sinh[#]^2] < 10^-9 &]];
check["a pulse Sech^2 gives 2/3 of its top", Integrate[Sech[y]^4, {y, -Infinity, Infinity}]/Integrate[Sech[y]^2, {y, -Infinity, Infinity}] == 2/3];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
