#!/usr/bin/env wolframscript
(* The formulas of docs/quantum-pool.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/pool.wls

   A second opinion on pool.py and the proofs in lean/, by other routes where there are any: chances from its own distributions, inequalities from Resolve,
   the heating from NDSolve and the disc from its own Hankel functions. Everything here has a second route there, so nothing in QMKit rests on Wolfram, and
   nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_, assume_ : True] := AllTrue[Flatten[{e}], FullSimplify[#, assume] === 0 &];
$Assumptions = Element[{a, b, hb, t, T, V, lam, d, dt, r}, PositiveReals] && Element[{x, x0, v0, u, w, th, m, y1, y2, p1, p2, q1, q2, rx, ry}, Reals];

(* A ball that meets nothing. *)
s2 = a^2 + I hb t/2;
psi = (2 Pi)^(-1/4) Sqrt[a]/Sqrt[s2] Exp[I v0 (x - x0)/hb - I v0^2 t/(2 hb) - (x - x0 - v0 t)^2/(4 s2)];
check["the packet solves Schroedinger's equation", zero[(I hb D[psi, t] + hb^2/2 D[psi, x, x])/psi]];
wide = a^2 + (hb t/(2 a))^2;
check["its density is a normal distribution of variance a^2 + (hb t/2a)^2",
  zero[ComplexExpand[2 Re[I v0 (x - x0)/hb - I v0^2 t/(2 hb) - (x - x0 - v0 t)^2/(4 s2)]] + (x - x0 - v0 t)^2/(2 wide)]
    && zero[a/Sqrt[ComplexExpand[s2 Conjugate[s2]]] - 1/Sqrt[wide]]];
start[q_] := (2 Pi)^(-1/4)/Sqrt[a] Exp[-q^2/(4 a^2)];
check["its Wigner function is a proper chance, normal in place and velocity",
  zero[Integrate[start[u + y1] start[u - y1] Exp[2 I w y1/hb], {y1, -Infinity, Infinity}]/(Pi hb)
    - PDF[NormalDistribution[0, a], u] PDF[NormalDistribution[0, hb/(2 a)], w]]];
fly = {{1, 0, t, 0}, {0, 1, 0, t}, {0, 0, 1, 0}, {0, 0, 0, 1}};
own = DiagonalMatrix[{a^2, b^2, (hb/(2 a))^2, (hb/(2 b))^2}];
spreads[c0_] := Module[{o = c0}, Do[o[[i, j]] += t c0[[i + 2, j]], {i, 2}, {j, 4}]; Do[o[[i, j]] += t o[[i, j + 2]], {i, 4}, {j, 2}]; o];
flown = Covariance[TransformedDistribution[{y1 + t p1, y2 + t p2, p1, p2}, {y1, y2, p1, p2} \[Distributed] MultinormalDistribution[{0, 0, 0, 0}, own]]];
check["`spreads` is the covariance of beams that fly for t", zero[spreads[own] - flown] && zero[spreads[Array[c, {4, 4}]] - fly . Array[c, {4, 4}] . Transpose[fly]]];
check["no wave at rest is narrower after T than the one that starts with a^2 = hb T/2",
  Resolve[ForAll[{a, hb, T}, a > 0 && hb > 0 && T > 0, a^2 + (hb T/(2 a))^2 >= hb T && Equivalent[a^2 + (hb T/(2 a))^2 == hb T, 2 a^2 == hb T]], Reals]];
check["the film is friction by the speed over the time left",
  zero[(DSolveValue[{q''[s] == -q'[s]/(L - s), q[0] == x0, q'[0] == v0 pace}, q[s], s] - x0 - v0 pace (s - s^2/(2 L))), 0 < s < L && pace > 0]];

(* Hits and cushions. *)
n = {Cos[th], Sin[th]};
hit = ArrayFlatten[{{IdentityMatrix[2] - Outer[Times, n, n], Outer[Times, n, n]}, {Outer[Times, n, n], IdentityMatrix[2] - Outer[Times, n, n]}}];
check["`knock` turns the four velocities by a mirror: it keeps their squares, undoes itself, and has the determinant -1",
  zero[{Transpose[hit] . hit - IdentityMatrix[4], hit . hit - IdentityMatrix[4], Det[hit] + 1}]];
check["it keeps the momentum, and what each has along the line of the middles changes hands",
  zero[{ArrayFlatten[{{IdentityMatrix[2], IdentityMatrix[2]}}] . (hit - IdentityMatrix[4]), Join[n, {0, 0}] . hit - Join[{0, 0}, n]}]];
check["`meets` gives a time at which the distance is r, and the first one",      (* bb is x.v, cc is x^2 - r^2 and vv is v^2 *)
  Resolve[ForAll[{bb, cc, vv, root}, vv >= 0 && root >= 0 && root^2 == bb^2 - vv cc && bb < 0 && cc > 0,
    vv cc^2 + 2 bb cc (-bb + root) + cc (-bb + root)^2 == 0 && vv cc + bb (-bb + root) <= 0], Reals]];
check["a wave less its image vanishes at the cushion, and the two overlap by Exp[-d^2/2a^2]",
  zero[{(psi - (psi /. x -> 2 h - x)) /. x -> h, Integrate[start[u + d] start[u - d], {u, -Infinity, Infinity}] - Exp[-d^2/(2 a^2)]}, h > 0]];
check["two places of the recoiling ball that lie d apart leave Exp[-d^2/8a^2] of the fringe", zero[Integrate[start[u] start[u - d], {u, -Infinity, Infinity}] - Exp[-d^2/(8 a^2)]]];

(* The collapse. The table after a reading is the one of the joint distribution given what was read, and the kick. *)
c4 = {{2, 1/3, 1/2, 1/5}, {1/3, 1, -1/4, 1/7}, {1/2, -1/4, 3, 1/2}, {1/5, 1/7, 1/2, 2}};
see = {{1, 0, 0, 0}, {0, 1, 0, 0}};
bayes = Inverse[Inverse[c4] + Transpose[see] . see/V];
{pp, qq, ss} = {c4[[1, 1]] + V, c4[[2, 2]] + V, c4[[1, 2]]};
det = pp qq - ss^2;
gain = Table[{(c4[[i, 1]] qq - c4[[i, 2]] ss)/det, (c4[[i, 2]] pp - c4[[i, 1]] ss)/det}, {i, 4}];
check["`read` is Bayes' rule for places and velocities, at an example with linked axes and every V",
  zero[c4 - gain . see . c4 - bayes] && zero[bayes . Transpose[see]/V - gain]];
check["what it takes for the chance of a reading is that of the joint normal distribution",
  zero[Exp[-(qq rx^2 - 2 ss rx ry + pp ry^2)/(2 det)]/(2 Pi Sqrt[det]) - PDF[MultinormalDistribution[{0, 0}, c4[[;; 2, ;; 2]] + V IdentityMatrix[2]], {rx, ry}]]];
moments[z_] := {1/(4 Re[z]), -hb Im[z]/(2 Re[z]), hb^2 Abs[z]^2/Re[z]};
{pl, li, sp} = ComplexExpand[moments[m1 + I n1], TargetFunctions -> {Re, Im}];
check["the wave itself, times the root of that chance, gives the same with the kick hb^2/4V, and stays as sharp as it can be",
  zero[ComplexExpand[moments[m1 + 1/(4 V) + I n1], TargetFunctions -> {Re, Im}] - {pl - pl^2/(pl + V), li - pl li/(pl + V), sp - li^2/(pl + V) + hb^2/(4 V)},
    m1 > 0 && Element[n1, Reals]] && zero[pl sp - li^2 - hb^2/4, m1 > 0 && Element[n1, Reals]]];
check["two places u apart keep Exp[-u^2/8V] in a reading",
  zero[Integrate[Sqrt[PDF[NormalDistribution[0, Sqrt[V]], rx] PDF[NormalDistribution[u, Sqrt[V]], rx]], {rx, -Infinity, Infinity}] - Exp[-u^2/(8 V)]]];
moved[rate_] := Module[{h0 = 0.015, dd = 2.4, run = 8., noise, end, pl, li, sp},
  noise = dd^2/(8 rate);
  end = NDSolveValue[{pl'[s] == 2 li[s] - pl[s]^2/noise, li'[s] == sp[s] - pl[s] li[s]/noise, sp'[s] == h0^2/(4 noise) - li[s]^2/noise,
    pl[0] == h0 run/2, li[0] == 0, sp[0] == h0/(2 run)}, pl[run], {s, 0, run}];
  Mean[RayleighDistribution[Sqrt[h0 run + 2 h0^2 rate/dd^2 run^3/3 - end]]]/dd];
check["the collapse moves a resting ball by 0.097, 0.124, 0.153 and 0.197 balls at the rates 0.5, 1, 2 and 5",
  Max[Abs[moved /@ {0.5, 1, 2, 5} - {0.0974, 0.1242, 0.1528, 0.1972}]] < 0.0005];

(* The lot of `#thin`: with what is left of the lot in [0, 1), each branch of the weight w < 1 stays with the chance w, and what is left is even again. *)
check["what the lot leaves is spread evenly again, and a branch of the weight w stays with the chance w",
  zero[CDF[TransformedDistribution[Mod[q - 3/10, 1], q \[Distributed] UniformDistribution[{0, 1}]], z] - z, 0 < z < 1]
    && Probability[q < 3/10, q \[Distributed] UniformDistribution[{0, 1}]] == 3/10];

(* Waves that bend round a ball. *)
S[k_, z_] := -HankelH2[k, z]/HankelH1[k, z];
list = N[Table[S[k, 60], {k, 0, 90}], 30];
handed = 2 Total[1 - Re[Rest[list] Conjugate[Most[list]]]]/60;
all = (Abs[1 - First[list]]^2 + 2 Total[Abs[1 - Rest[list]]^2])/60;
check["hard balls hand over 8a/3 of momentum, waves at k a = 60 half a per cent more, and their whole scattering is 4.13 a",
  Integrate[Sin[q/2]/2 (1 - Cos[q]), {q, 0, 2 Pi}] == 8/3 && Abs[handed/(8/3) - 1.0049] < 0.0002 && Abs[all - 4.1298] < 0.0002];

Print[Count[results, True], " of ", Length[results], " passed"];
Exit[If[And @@ results, 0, 1]]
