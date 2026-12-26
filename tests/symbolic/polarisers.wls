#!/usr/bin/env wolframscript
(* The formulas of docs/polarisers.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/polarisers.wls

   A second opinion on polarisers.py and the proofs in lean/, by other routes: light as a density matrix with Pauli matrices, filters and plates as functions of a
   matrix, and turns of the sphere by RotationMatrix. Everything here has a second route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
$Assumptions = Element[{th, ph, de, s1, s2, s3, wt}, Reals] && p > 0 && q > 0 && s0 > 0;
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[ComplexExpand[#]] === 0 &];

(* The Stokes vector is what Pauli matrices give: S1 with sigma_z, S2 with sigma_x, S3 with sigma_y. *)
sigma = {IdentityMatrix[2], PauliMatrix[3], PauliMatrix[1], PauliMatrix[2]};
rho = Total[{s0, s1, s2, s3} sigma]/2;
stokes[r_] := Tr[r . #] & /@ sigma;
n[t_] := {Cos[2 t], Sin[2 t], 0};
along[t_] := n[t] . sigma[[2 ;;]];
check["the four numbers and the density matrix are the same thing", zero[stokes[rho] - {s0, s1, s2, s3}]];

filter[t_, k_, l_] := Sqrt[k] (IdentityMatrix[2] + along[t])/2 + Sqrt[l] (IdentityMatrix[2] - along[t])/2;
plate[t_, d_] := MatrixExp[-I d along[t]/2];
s = {s1, s2, s3};
out = stokes[filter[th, p, q] . rho . filter[th, p, q]];
check["a filter: S0, the part along n, and the part across it",
  zero[out[[1]] - ((p + q) s0 + (p - q) n[th] . s)/2] && zero[out[[2 ;;]] - n[th] ((p - q) s0 + (p + q) n[th] . s)/2 - Sqrt[p q] (s - n[th] (n[th] . s))]];
turned = stokes[plate[th, de] . rho . ConjugateTranspose[plate[th, de]]];
check["a plate turns the sphere by delta about n", zero[turned - Prepend[RotationMatrix[de, n[th]] . s, s0]]];

port[r_, t_] := Tr[r . (IdentityMatrix[2] + along[t])/2];
check["the two ways out of the beam splitter add up to all that came, and differ by the part along n",
  zero[port[rho, th] + port[rho, th + Pi/2] - s0] && zero[port[rho, th] - port[rho, th + Pi/2] - n[th] . s]];
check["a half-wave plate at half the angle does what turning the splitter does",
  zero[port[plate[th, Pi] . rho . ConjugateTranspose[plate[th, Pi]], ph] - port[rho, 2 th - ph]]];

light[t_] := {Cos[t], Sin[t]};
share[ts__] := Times @@ (Abs[light[#1] . light[#2]]^2 & @@@ Partition[{ts}, 2, 1])/2;
check["three filters let sin^2(2 theta)/8 through, at most an eighth", zero[share[0, th, Pi/2] - Sin[2 th]^2/8] && MaxValue[Sin[2 x]^2/8, x] === 1/8];
check["N steps tend to all of what the first filter leaves, and lose pi^2/4N", Limit[Cos[Pi/(2 m)]^(2 m), m -> Infinity] === 1 && Limit[m (1 - Cos[Pi/(2 m)]^(2 m)), m -> Infinity] === Pi^2/4];
check["they never lose more than that, up to 400 steps", AllTrue[Range[400], N[Cos[Pi/(2 #)]^(2 #) - (1 - Pi^2/(4 #)), 30] > 0 &]];

circle = {{1, I}, {1, -I}}/Sqrt[2];
same[a_, b_] := zero[Outer[Times, a, Conjugate[a]] - Outer[Times, b, Conjugate[b]]];
check["a half-wave plate mirrors: phi goes to 2 theta - phi", same[plate[th, Pi] . light[ph], light[2 th - ph]]];
check["a quarter-wave plate at 45 degrees makes light go round", same[plate[ph + Pi/4, Pi/2] . light[ph], circle[[2]]] && same[plate[ph - Pi/4, Pi/2] . light[ph], circle[[1]]]];
check["a second plate at 90 degrees undoes the first", zero[plate[th + Pi/2, de] . plate[th, de] - IdentityMatrix[2]]];
check["(1, i) turns anticlockwise for someone who faces the light, and its spin is +1",
  zero[ComplexExpand[Re[circle[[1]] Exp[-I wt]]] - light[wt]/Sqrt[2]] && zero[PauliMatrix[2] . circle[[1]] - circle[[1]]]];
check["light at phi is the two circular states with the phase 2 phi between them", zero[light[ph] - (Exp[-I ph] circle[[1]] + Exp[I ph] circle[[2]])/Sqrt[2]]];

Print[Count[results, True], " of ", Length[results], " hold"];
If[! And @@ results, Exit[1]];
