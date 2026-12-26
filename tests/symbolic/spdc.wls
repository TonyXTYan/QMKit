#!/usr/bin/env wolframscript
(* The formulas of docs/spdc.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/spdc.wls

   A second opinion on spdc.py and the proofs in lean/, by other routes where there are any: the poling and the overlaps from Integrate, the best Bell value from the
   eigenvalues of the correlations, and the angle of BBO to thirty digits. Everything here has a second route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_, assume_ : True] := AllTrue[Flatten[{e}], FullSimplify[#, assume] === 0 &];

(* Waves in a crystal: K x (K x E) + k0^2 eps E = 0. *)
bigK = {x, y, z};
det[eps_] := Det[KroneckerProduct[bigK, bigK] - bigK.bigK IdentityMatrix[3] + k0^2 eps];
axis = {Sin[t], 0, Cos[t]};
one = det[o IdentityMatrix[3] + (e - o) KroneckerProduct[axis, axis]];
check["one optic axis: an ordinary wave and an extraordinary one",
  zero[one - k0^2 (bigK.bigK - o k0^2) (o (bigK.bigK - (bigK.axis)^2) + e (bigK.axis)^2 - o e k0^2)]];
kz = z /. Solve[(bigK.axis)^2/o + (bigK.bigK - (bigK.axis)^2)/e == k0^2, z][[2]];
ahead = Simplify[(kz /. {x -> 0, y -> 0})/k0, k0 > 0 && o > 0 && e > 0];
check["straight ahead 1/n^2 = Cos^2/no^2 + Sin^2/ne^2", zero[1/ahead^2 - Cos[t]^2/o - Sin[t]^2/e, k0 > 0 && o > 0 && e > 0]];
check["the walk-off is -dkz/dkx = n^2 (1/no^2 - 1/ne^2) Sin Cos",
  zero[(-D[kz, x] /. {x -> 0, y -> 0}) - ahead^2 (1/o - 1/e) Sin[t] Cos[t], k0 > 0 && o > 0 && e > 0]];
three = det[DiagonalMatrix[{c, b, a}]];
check["three indices: Fresnel's equation is quadratic in kz^2, and straight ahead has the indices of the two other axes",
  Exponent[three, z] == 4 && zero[Coefficient[three, z, {1, 3}]] && zero[(three /. {x -> 0, y -> 0}) - k0^2 a (z^2 - b k0^2) (z^2 - c k0^2)]];

outer = Discriminant[three /. z -> Sqrt[w], w]/k0^4;
check["how far kz falls without large numbers that cancel: under Fresnel's inner root is a square less a small rest",
  zero[outer - With[{g = k0^2 a (c - b), f = (a - b) y^2, h = (a - c) x^2}, g^2 - 2 g (f - h) + (f + h)^2]]];
check["and with one axis, under the root is lead k0^2 less x^2/(o e) and lead y^2/e",
  With[{lead = Cos[t]^2/o + Sin[t]^2/e}, zero[(lead kz + Sin[t] Cos[t] (1/o - 1/e) x)^2 - (lead k0^2 - x^2/(o e) - lead y^2/e)]]];

(* Slices, and poling. *)
check["slices add up to Sin[u]/u", zero[Integrate[Exp[I 2 u s], {s, -1/2, 1/2}] - Sin[u]/u, u > 0]];
check["a Gaussian with the same mean square gives Exp[-u^2/6]", zero[CharacteristicFunction[NormalDistribution[0, StandardDeviation[UniformDistribution[{-1/2, 1/2}]]], 2 u] - Exp[-u^2/6]]];
check["the area is SinIntegral[2 v] - Sin[v]^2/v", zero[Integrate[Sinc[u]^2, {u, 0, v}, Assumptions -> v > 0] - SinIntegral[2 v] + Sin[v]^2/v, v > 0]];
check["poling leaves 2/Pi", Integrate[Sign[Cos[u]] Cos[u], {u, -Pi, Pi}]/(2 Pi) == 2/Pi];

(* The pair. *)
check["the overlap of a head start between 0 and D is a triangle",
  zero[Integrate[Boole[0 <= s <= d && 0 <= 2 h - s <= d]/d, {s, -Infinity, Infinity}, Assumptions -> d > 0 && 0 < h < d] - (1 - Abs[d - 2 h]/d), d > 0 && 0 < h < d]];
f[s_, i_] := Exp[-(s + i)^2/(4 p^2) - (s - i)^2/(4 q^2)];
norm = Integrate[f[s, i]^2, {s, -Infinity, Infinity}, {i, -Infinity, Infinity}, Assumptions -> p > 0 && q > 0];
rho = Integrate[f[s, i] f[r, i], {i, -Infinity, Infinity}, Assumptions -> p > 0 && q > 0 && Element[s | r, Reals]]/norm;
check["two Gaussians have the purity 2 p q/(p^2 + q^2)",
  zero[Integrate[rho^2, {s, -Infinity, Infinity}, {r, -Infinity, Infinity}, Assumptions -> p > 0 && q > 0] - 2 p q/(p^2 + q^2), p > 0 && q > 0]];
state = {{0, 0, 0, 0}, {0, 1/2, V/2, 0}, {0, V/2, 1/2, 0}, {0, 0, 0, 0}};
table = Table[Tr[state.KroneckerProduct[PauliMatrix[m], PauliMatrix[n]]], {m, 3}, {n, 3}];
squares = Eigenvalues[Transpose[table].table];
check["by Horodecki's rule the best Bell value is 2 Sqrt[1 + V^2]",
  Sort[squares] === Sort[{1, V^2, V^2}] && TrueQ[FullSimplify[2 Sqrt[Max[Total /@ Subsets[squares, {2}]]] == 2 Sqrt[1 + V^2], 0 <= V <= 1]]];

(* Doubling, and numbers. *)
check["Tanh and Sech solve the coupled equations", zero[{D[Sech[g u], u] - I g Sech[g u] (I Tanh[g u]), D[I Tanh[g u], u] - I g Sech[g u]^2}]];
no[l_] := Sqrt[1 + 90291/10^5 l^2/(l^2 - 3926/10^6) + 83155/10^5 l^2/(l^2 - 18786/10^6) + 76536/10^5 l^2/(l^2 - 6001/100)];
ne[l_] := Sqrt[1 + 1151075/10^6 l^2/(l^2 - 7142/10^6) + 21803/10^5 l^2/(l^2 - 2259/10^5) + 656/1000 l^2/(l^2 - 263)];
bbo = w /. FindRoot[Cos[w]^2/no[405/1000]^2 + Sin[w]^2/ne[405/1000]^2 == 1/no[81/100]^2, {w, 1/2}, WorkingPrecision -> 30];
check["BBO of type I is matched for 405 nm at 28.8506 degrees", Abs[bbo - 0.50353716018987] < 10^-13];

Print[If[And @@ results, "all ", "NOT all "], Length[results], " statements hold"];
If[! And @@ results, Exit[1]];
