#!/usr/bin/env wolframscript
(* The formulas of docs/decoherence.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/decoherence.wls

   A second opinion on decoherence.py and on Noise.lean, NoiseRuns.lean and NoiseCloud.lean in lean/, by other routes where there are any: the master equation is solved
   by MatrixExp, T2 <= 2 T1 comes from Resolve, the means over random turns from Wolfram's own distributions, and the soft cloud from all its moments at once,
   for any number of levels. Everything here has a second route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_, assume_ : True] := AllTrue[Flatten[{e}], FullSimplify[#, assume] === 0 &];
$Assumptions = Element[{G, t, v, h, a, c}, PositiveReals] && Element[{x, y, z, phi, x1, z1}, Reals] && 0 <= w <= 1 && 0 < lost < 1;

(* The master equation as a matrix that acts on the arrow and 1, and what it has done after a time t. *)
pauli = PauliMatrix /@ {1, 2, 3}; one = IdentityMatrix[2];
{down, up} = {{{0, 1}, {0, 0}}, {{0, 0}, {1, 0}}};
state[r_] := (one + r . pauli)/2;
arrow[rho_] := Tr[# . rho] & /@ pauli;
dag = ConjugateTranspose;
rate[jumps_, rho_] := Total[#1 (#2 . rho . dag[#2] - (dag[#2] . #2 . rho + rho . dag[#2] . #2)/2) & @@@ jumps];
after[jumps_] := Module[{b = arrow[rate[jumps, one/2]], m}, m = Transpose[arrow[rate[jumps, #/2]] & /@ pauli];
  Simplify[(MatrixExp[t ArrayFlatten[{{m, Transpose[{b}]}, {0, 0}}]] . {x, y, z, 1})[[;; 3]]]];
k = Exp[-G t];
check["the purity is (1 + r^2)/2", zero[Tr[state[{x, y, z}] . state[{x, y, z}]] - (1 + x^2 + y^2 + z^2)/2]];
kinds = {
  {"dephasing", {{G/2, pauli[[3]]}}, {k x, k y, z}, k^2}, {"dephasing about x", {{G/2, pauli[[1]]}}, {x, k y, k z}, k^2},
  {"depolarising", {G/4, #} & /@ pauli, {k x, k y, k z}, k^3}, {"amplitude damping", {{G, down}}, {Sqrt[k] x, Sqrt[k] y, 1 - k (1 - z)}, k^2},
  {"damping in warm surroundings", {{G (1 - w), down}, {G w, up}}, {Sqrt[k] x, Sqrt[k] y, 1 - 2 w + k (z - 1 + 2 w)}, k^2}};
check[#1 <> ": the exponential of the master equation takes the arrow there, and leaves that share of the volume",
  With[{got = after[#2]}, zero[got - #3] && zero[Det[D[got, {{x, y, z}}]] - #4]]] & @@@ kinds;
check["from state 1 the arrow is gone at Log[2]/G", zero[kinds[[4, 3]] /. {x -> 0, y -> 0, z -> -1, t -> Log[2]/G}]];

(* T2 <= 2 T1. *)
inside = Resolve[ForAll[{x1, z1}, x1^2 + z1^2 == 1, a^2 x1^2 + (1 - c (1 - z1))^2 <= 1], Reals];
check["a map that draws the ball up to state 0 keeps it inside itself exactly if a^2 <= c", Resolve[ForAll[{a, c}, a > 0 && 0 < c <= 1, Equivalent[inside, a^2 <= c]], Reals]];

(* Single qubits: the mean over their luck. *)
r = {x, y, z};
check["turns about z by a normal angle of the variance 2 G t leave Exp[-G t] of the part across",
  zero[Expectation[RotationMatrix[phi, {0, 0, 1}] . r, phi \[Distributed] NormalDistribution[0, Sqrt[2 G t]]] - {k x, k y, z}]];
axis = {Sin[th] Cos[ph], Sin[th] Sin[ph], Cos[th]};
round = Integrate[(Cos[ang] r + Sin[ang] Cross[axis, r] + (1 - Cos[ang]) axis (axis . r)) Sin[th]/(4 Pi), {th, 0, Pi}, {ph, 0, 2 Pi}];
shrink[v_] := (1 + 2 (1 - v) Exp[-v/2])/3;
check["a turn by three normal numbers of the variance v multiplies the mean by (1 + 2 (1 - v) Exp[-v/2])/3",
  zero[Expectation[round, ang \[Distributed] MaxwellDistribution[Sqrt[v]]] - shrink[v] r]];
check["which is 1 - v + 5 v^2/12 and more, not Exp[-v]", Normal[Series[shrink[v], {v, 0, 2}]] === 1 - v + 5 v^2/12];
check["it falls all the way to v = 3 and is convex there, so each share down to that has one v, and Newton's steps come from one side",
  zero[shrink'[v] + Exp[-v/2] (1 - v/3)] && zero[shrink''[v] - Exp[-v/2] (5 - v)/6]];
newton[a_][q_] := q + (shrink[q] - Exp[-a])/(Exp[-q/2] (1 - q/3));
check["four of Newton's steps from v = G dt give it to 30 digits for every step of the lab",
  AllTrue[N[Range[1, 20]/200, 80], Abs[shrink[Nest[newton[#], #, 4]] - Exp[-#]] < 10^-30 &]];

(* One step of a leak: down, up, or one of two ways for nothing to happen. *)
{p0, p1} = {(1 + z)/2, (1 - z)/2};
cold = 1 - lost p1; hot = 1 - lost p0;
step = {{(1 - w) lost p1, {0, 0, 1}}, {w lost p0, {0, 0, -1}},
  {(1 - w) cold, {x Sqrt[1 - lost], y Sqrt[1 - lost], p0 - p1 (1 - lost)}/cold}, {w hot, {x Sqrt[1 - lost], y Sqrt[1 - lost], p0 (1 - lost) - p1}/hot}};
check["the chances of a step add up to 1 and its mean is the channel",
  zero[{Total[step[[All, 1]]] - 1, Total[Times @@@ step] - {Sqrt[1 - lost] x, Sqrt[1 - lost] y, 1 - 2 w + (1 - lost) (z - 1 + 2 w)}}]];
check["a pure state for which nothing came is still pure", zero[(Total[step[[3, 2]]^2] - 1) /. x -> Sqrt[1 - y^2 - z^2]] && zero[(Total[step[[4, 2]]^2] - 1) /. x -> Sqrt[1 - y^2 - z^2]]];
u1 = p1 k/(p0 + p1 k); (* the chance of 1 at the time t if nothing has come *)
check["as long as nothing comes, 1 gets less likely as the step says for a short time, and in the end a share |c1|^2 of the qubits has jumped",
  zero[{D[u1, t] + G u1 (1 - u1), D[Log[p0 + p1 k], t] + G u1, Limit[p0 + p1 k, t -> Infinity] - p0}, -1 < z < 1]];

(* The soft cloud, for any number K of levels in the rest. *)
$Assumptions = $Assumptions && K >= 2 && m >= 0 && 0 < s < 1;
check["det rho is (1 - r^2)/4", zero[Det[state[r]] - (1 - r . r)/4]];
column = Integrate[(h^2 - d^2)^(K - 2), {d, -h, h}];
check["seen through, the cloud is (1 - s)^(K - 3/2) as thick as in the middle", zero[(column /. h -> Sqrt[1 - s])/(column /. h -> 1) - (1 - s)^(K - 3/2)]];
over[f_] := Integrate[q^2 (1 - q^2)^(K - 2) f, {q, 0, 1}]/Integrate[q^2 (1 - q^2)^(K - 2), {q, 0, 1}];
check["the mean of r^2 is 3/(2 K + 1)", zero[over[q^2] - 3/(2 K + 1)]];
(* Two rows of K complex normal numbers are the amplitudes. Their table of products has w11 = A, |w12|^2 = A E and w22 = E + B, where A, E and B are independent Gamma
   numbers with K, 1 and K - 1. So 1 - r^2 = 4 det/tr^2 = 4 A B/T^2, and T = A + E + B is a Gamma number with 2 K that says nothing about A B/T^2. *)
mean[n_, p_] := Expectation[g^p, g \[Distributed] GammaDistribution[n, 1]];
check["every moment of 1 - r^2 over random pure states is the cloud's, so with no direction above another the density is (1 - r^2)^(K - 2)",
  zero[4^m mean[K, m] mean[K - 1, m]/mean[2 K, 2 m] - over[(1 - q^2)^m]]];
Print[Count[results, True], " of ", Length[results], " passed"];
Exit[If[And @@ results, 0, 1]]
