#!/usr/bin/env wolframscript
(* The formulas of docs/galaxy.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/galaxy.wls

   A second opinion on galaxy.py and the proofs in lean/, by other routes where there are any: shells from its own integrals over a ball, the potentials from DSolve, sums
   over images and waves in closed form, inequalities from Resolve and Reduce, and the core of a halo that scatters on itself from NDSolve. Everything here has a second
   route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_, assume_ : True] := AllTrue[Flatten[{e}], FullSimplify[#, assume] === 0 &];
$Assumptions = Element[{r, s, x, u, m, G, M, a, k, R0, al, rs, sig, rho}, PositiveReals];
speed[phi_] := r D[phi, r];

(* Shells and a graviton with a mass. *)
check["the potential outside a mass that dies away far out and solves the massive equation is e^(-m r)/r",
  With[{p = DSolveValue[{p''[r] + 2 p'[r]/r == m^2 p[r]}, p[r], r]}, zero[D[r Exp[m r] (p /. C[2] -> 0), r]] && Limit[p /. {C[1] -> 0, C[2] -> 1}, r -> Infinity, Assumptions -> m > 0] =!= 0]];
mean[f_, far_] := Integrate[(f /. dd -> Sqrt[r^2 + s^2 - 2 r s u])/2, {u, -1, 1}, Assumptions -> far && r > 0 && s > 0 && m > 0];
check["the mean of 1/d over a shell is 1/r outside and 1/s inside", zero[mean[1/dd, r > s > 0] - 1/r, r > s > 0] && zero[mean[1/dd, s > r > 0] - 1/s, s > r > 0]];
check["and that of e^(-m d)/d has sinh of the nearer times e^- of the further",
  zero[mean[Exp[-m dd]/dd, r > s > 0] - Exp[-m r]/r Sinh[m s]/(m s), r > s > 0] && zero[mean[Exp[-m dd]/dd, s > r > 0] - Exp[-m s]/s Sinh[m r]/(m r), s > r > 0]];
check["`faded` for shells on either side",
  zero[speed[-G M Exp[-m r]/r Sinh[m s]/(m s)] - G/r (1 + m r) Exp[-m r] M Sinh[m s]/(m s)]
    && zero[speed[-G M Exp[-m s]/s Sinh[m r]/(m r)] + G/r (m r Cosh[m r] - Sinh[m r]) M Exp[-m s]/(m s)]];
check["a shell within the orbit never pulls harder than Newton's (numbers)", NMaxValue[{(1 + x) Exp[-x] Sinh[y]/y, 0 < y <= x <= 50}, {x, y}] <= 1 + 10^-8];
check["and a point's pull is within x^2/2 of Newton's", Reduce[ForAll[x, 0 < x < 10, 1 - x^2/2 <= (1 + x) Exp[-x] <= 1], Reals]];

(* Halos. *)
cusp = Log[1 + x] - x/(1 + x);
check["`cusp` is the mass of the usual halo", zero[Integrate[y/(1 + y)^2, {y, 0, x}] - cusp]];
check["its orbits are fastest at 2.1626 r_s (numbers)", Abs[(x /. FindRoot[D[cusp/x, x] == 0, {x, 2}]) - 2.1626] < 10^-4];
part[1] = ArcTan[u]; part[n_] := u/(1 + u^2)^(n - 1)/(2 (n - 1)) + (2 n - 3)/(2 (n - 1)) part[n - 1];
check["`lump` is the mass of the wave's core, all of which is 33 Pi/4096", zero[Integrate[y^2/(1 + y^2)^8, {y, 0, u}] - part[7] + part[8]] && Limit[part[7] - part[8], u -> Infinity] === 33 Pi/4096];
iso = sig^2/(2 Pi G r^2);
check["the halo with one warmth that falls as 1/r^2 solves Poisson's equation with the pressure",
  zero[D[r^2 D[Log[iso], r], r]/r^2 + 4 Pi G iso/sig^2] && zero[G Integrate[4 Pi s^2 (iso /. r -> s), {s, 0, r}]/r - 2 sig^2]];

(* A light scalar field that is hidden within rs: f'' + 2f'/r = 4 Pi G al rho outside, with no slope at rs. *)
inside[q_] := 4 Pi rho q^(3 - p)/(3 - p); (* the mass inside q for a density rho/r^p *)
slope = f'[r] /. First[DSolve[{f''[r] + 2 f'[r]/r == 4 Pi G al rho r^-p, f'[rs] == 0}, f, r]];
check["`boost`, for any density that is a power of r", zero[Integrate[4 Pi s^2 rho s^-p, {s, 0, r}, Assumptions -> r > 0 && 0 < p < 3] - inside[r], 0 < p < 3]
  && zero[G inside[r]/r^2 + slope - G inside[r]/r^2 (1 + al (1 - inside[rs]/inside[r])), r > rs > 0 && 0 < p < 3]];

(* One more dimension. *)
images = 2 R0/r^2 + 2 Sum[2 R0/(r^2 + (2 Pi R0 n)^2), {n, 1, Infinity}];
check["the images of a point on a circle add up to Coth[r/2R]/r", zero[images - Coth[r/(2 R0)]/r]];
check["and so do the waves around it", zero[1 + 2 Sum[Exp[-n x], {n, 1, Infinity}] - Coth[x/2]]];
check["`rolled`", zero[speed[-Coth[r/(2 R0)]/r] r - (Coth[r/(2 R0)] + r/(2 R0)/Sinh[r/(2 R0)]^2)]];

(* MOND. *)
mond[g_] := g/(1 - Exp[-Sqrt[g/a]]);
check["far out v^4 = G M a", Limit[(r mond[G M/r^2])^2, r -> Infinity] === G M a];
check["the pull lies between Newton's, the flat one, and both together: with g = a x^2",
  Reduce[ForAll[x, 0 < x < 100, (1 + x) Exp[-x] <= 1 && 1 - Exp[-x] <= x], Reals]]; (* the two that x^2/(1 - e^-x) >= x and <= x^2 + x come to *)

(* Freeman's disc, and the core of a halo that scatters on itself, from its own solver. *)
check["v^2 of the exponential disc from its waves is Freeman's formula (numbers)",
  Max[Table[Abs[NIntegrate[q k BesselJ[1, k q]/(1 + k^2)^(3/2), {k, 0, Infinity}, Method -> "ExtrapolatingOscillatory"]
    - 2 (q/2)^2 (BesselI[0, q/2] BesselK[0, q/2] - BesselI[1, q/2] BesselK[1, q/2])], {q, {0.5, 2.2, 6.}}]] < 10^-8];
(* A halo of 10^11 solar masses with sigma/m = 3 cm^2/g for 10^10 years, and 2 10^9 solar masses that shine as M r^2/(r + 1)^2. The numbers are what `hidden` gives. *)
Module[{g0 = 4.300917270036279*^-6, h0 = 0.0674, m200 = 10.^11, edge, c, scale, core, out, mass, often, solve, r1, root, wide, mid},
  edge = CubeRoot[g0 m200/(100 h0^2)]; c = 10^(0.905 - 0.101 Log10[m200 0.671/10^12]); scale = edge/c;
  core = m200/(4 Pi scale^3 (Log[1 + c] - c/(1 + c)));
  out[q_] := core/((q/scale) (1 + q/scale)^2); mass[q_] := 4 Pi core scale^3 (Log[1 + q/scale] - (q/scale)/(1 + q/scale));
  often = 3 (10^-4/3.0856775814913673*^19^2) 10^3 (1.3271244*^20/6.6743*^-11) 10 (10^9 365.25 86400/3.0856775814913673*^16) 4/Sqrt[Pi];
  r1[w_?NumericQ] := q /. FindRoot[Log[out[q] often w] == 0, {q, 3, 10^-3, edge}];
  solve[mid_?NumericQ, w_?NumericQ] := NDSolveValue[{h'[q] == -g0 (n[q] + 2*^9 q^2/(q + 1)^2)/(w^2 q^2), n'[q] == 4 Pi q^2 mid Exp[h[q]], h[10^-5] == 0, n[10^-5] == 4 Pi mid 10^-15/3}, {h, n}, {q, 10^-5, r1[w]}, PrecisionGoal -> 9, AccuracyGoal -> 9];
  miss[lm_?NumericQ, lw_?NumericQ] := With[{e = r1[Exp[lw]], z = solve[Exp[lm], Exp[lw]]}, {lm + z[[1]][e] - Log[out[e]], Log[z[[2]][e]/mass[e]]}];
  root = FindRoot[miss[lm, lw] == {0, 0}, {{lm, Log[1.9*^8], Log[2.2*^8]}, {lw, Log[57.], Log[58.]}}];
  {mid, wide} = Exp[{lm, lw} /. root];
  Print["        middle ", mid, ", warmth ", wide, ", r1 ", r1[wide]];
  check["the core of a halo that scatters on itself, solved here, is that of `hidden` (numbers)", Abs[mid/2.091418*^8 - 1] < 0.0002 && Abs[wide/57.3502 - 1] < 0.0001]];

Print[Count[results, True], " of ", Length[results], " passed"];
Exit[If[And @@ results, 0, 1]]
