(* ::Package:: *)

(* Perturbation theory to any order for a small Hermitian matrix H0 + strength V. Exact numbers give exact coefficients, and V may hold symbols. *)

(* The levels of H0, lowest first, its states as columns, and V between them. *)
between[p_] := Module[{h0 = hermitian[p["H0"], "H0"], v = hermitian[p["V"], "V"], e, u},
  If[Not[numeric[h0]], refuse["H0 must hold numbers"]];
  If[Length[v] =!= Length[h0], refuse["V must have ", Length[h0], " rows, got ", Length[v]]];
  within[p, "level", 1, Length[h0]];
  {e, u} = spectrum[h0];
  {e, Transpose[u], Conjugate[u] . v . Transpose[u]}]
(* Levels closer than this share of the largest distance between two count as equal. *)
equals[e_, a_, b_] := TrueQ[Abs[N[e[[a]] - e[[b]]]] <= 10.^-9 N[Last[e] - First[e]]]
(* The coefficients of a product of two series of matrices, as far as both go. *)
seriesProduct[a_, b_] := Table[Sum[a[[j]] . b[[k - j + 1]], {j, k}], {k, Length[a]}]

defineObject[PerturbExpand, {"H0", "V", "level", "order" -> 2, "within" -> 0},
  "the series of a level of H0, counted from 1, in the strength of V, taken together with the levels that equal it or are no further away than within.",
  Module[{e, u, v, n, first, last, own, rest, one, omega, a, overlap, x, y, h, states},
    {e, u, v} = between[#];
    within[#, "order", 0, 200]; nonnegative[#, "within"]; known[#, "within"];
    n = Length[e]; first = last = #level;
    While[first > 1 && (TrueQ[e[[#level]] - e[[first - 1]] <= #within] || equals[e, first, first - 1]), first--];
    While[last < n && (TrueQ[e[[last + 1]] - e[[#level]] <= #within] || equals[e, last, last + 1]), last++];
    own = Range[first, last]; rest = Complement[Range[n], own];
    one = IdentityMatrix[Length[own]];
    (* Bloch's way: (H0 + s V) O = O a, where O is 1 among the levels themselves. What O has of the others goes order by order. *)
    omega = {IdentityMatrix[n][[All, own]]}; a = {DiagonalMatrix[e[[own]]]};
    Do[Module[{pushed = v . Last[omega], wave = ConstantArray[0, {n, Length[own]}]},
      AppendTo[a, pushed[[own]]];
      Do[pushed -= omega[[j + 1]] . a[[k - j + 1]], {j, k - 1}];
      Do[wave[[i]] = pushed[[i]]/(e[[own]] - e[[i]]), {i, rest}];
      AppendTo[omega, wave]], {k, #order}];
    (* The overlaps of the columns of O are x^2 with x Hermitian. Then those of O x^-1 are orthonormal, and x a x^-1 is Hermitian, in every order. *)
    overlap = seriesProduct[ConjugateTranspose /@ omega, omega];
    x = {one}; y = {one};
    Do[
      AppendTo[x, (overlap[[k + 1]] - Sum[x[[j + 1]] . x[[k - j + 1]], {j, k - 1}])/2];
      AppendTo[y, -Sum[x[[j + 1]] . y[[k - j + 1]], {j, k}]], {k, #order}];
    h = seriesProduct[seriesProduct[x, a], y];
    If[inexact[h] && numeric[h], h = (h + ConjugateTranspose /@ h)/2];
    states = u . # & /@ seriesProduct[omega, y];
    If[numeric[h] && Not[MatrixQ[Flatten[N[h], 1], NumberQ]], refuse["the coefficients are too large for numbers: take a lower order or a smaller V"]];
    <|"levels" -> own, "order" -> #order, "energies" -> real[Tr /@ h], "h" -> h, "states" -> states|>] &]

(* What the sums up to an order give at one strength: the energies, lowest first, and the states as columns. *)
member[PerturbExpand, "at", {"strength", "order" -> Automatic}, Module[{most = Length[#h] - 1, order, by = #strength, h, states, values, turn, vectors},
  order = #order /. Automatic -> most;
  If[Not[IntegerQ[order] && 0 <= order <= most], refuse["order must be a whole number from 0 to ", most, ", got ", order]];
  known[#, "strength"];
  {h, states} = Fold[by #1 + #2 &, Reverse[Take[#, order + 1]]] & /@ {#h, #states};
  If[Not[numeric[h]], refuse["V must hold numbers"]];
  {values, turn} = spectrum[hermitian[h, "the sum"]];
  vectors = leading[Normalize[#]] & /@ Transpose[states . Transpose[turn]];
  <|"values" -> values, "vectors" -> Transpose[vectors]|>] &]

define[PerturbMixing, {"H0", "V", "level"},
  "what each of the other levels brings in: how much of its state to first order, and its part of the energy to second.",
  Module[{e, u, v, others, gap},
    {e, u, v} = between[#];
    others = Complement[Range[Length[e]], {#level}];
    If[AnyTrue[others, i |-> equals[e, #level, i]], refuse["another level has the same energy: PerturbExpand takes them together"]];
    gap = e[[#level]] - e[[others]];
    <|"levels" -> others, "amplitudes" -> v[[others, #level]]/gap, "parts" -> abs2[v[[others, #level]]]/gap|>] &]

(* The nearest singular points, r e^(+-i phi), of a series whose coefficients c_k go as k^(-3/2) Cos[k phi + ...]/r^k, as they do near a square
   root. Then a_k = c_k k^(3/2) has a_k = s a_(k-1) - q a_(k-2), and s and q come from the last orders by least squares. *)
nearestPoints[c_] := Module[{last = Length[c] - 1, h, before, after, grows, k, a, now, one, two, aa, ab, bb, ay, by, det, s, q, under, root, angle},
  h = Max[3, Quotient[last, 4]];
  before = Max[Abs[c[[last - 2 h + 2 ;; last - h + 1]]]]; after = Max[Abs[c[[last - h + 2 ;;]]]];
  If[after == 0, Return[{Infinity, 0.}, Module]];
  (* The power goes out first, so that the numbers left are of one size. *)
  grows = If[before > 0, (Log[after] - Log[before])/h, 0.];
  k = Range[last - 2 h, last];
  a = Clip[k, {1, Infinity}]^1.5 (c[[k + 1]]/after) Exp[-grows (k - last)];
  now = a[[3 ;;]]; one = a[[2 ;; -2]]; two = -a[[;; -3]];
  {aa, ab, bb, ay, by} = {one . one, one . two, two . two, one . now, two . now};
  det = aa bb - ab^2;
  {s, q} = If[det > 10.^-12 (aa + bb)^2, {ay bb - by ab, aa by - ab ay}/det, {If[aa > 0, ay/aa, 0.], 0.}];
  under = s^2/4 - q;
  {root, angle} = If[under < 0, {Sqrt[q], ArcTan[s/2, Sqrt[-under]]}, {Abs[s]/2 + Sqrt[under], If[s >= 0, 0., N[Pi]]}];
  {If[root > 0, Exp[-grows]/root, Infinity], angle}]
define[PerturbRadius, {"coefficients"},
  "how far a series in the strength reaches, from its coefficients: the size and the angle of the nearest complex strength at which its level meets another. An estimate.",
  Module[{c = N[#coefficients], even, part, r, angle, other, off},
    If[Not[VectorQ[c, NumberQ] && Length[c] > 8], refuse["coefficients must be a list of finite numbers, those of the orders 0 to 8 at least"]];
    (* A series in the square of the strength: two pairs of points, so take the square for the variable. *)
    even = Length[c] > 16 && Max[Abs[c[[2 ;; ;; 2]]]] <= 10.^-12 Max[Abs[Rest[c]]];
    part[list_] := If[even, list[[;; ;; 2]], list];
    {r, angle} = nearestPoints[part[c]]; other = First[nearestPoints[part[Drop[c, -Quotient[Length[c], 6]]]]];
    If[even, {r, other, angle} = {Sqrt[r], Sqrt[other], angle/2}];
    off = If[r === other, 0., Abs[r - other]];
    <|"radius" -> r, "angle" -> angle, "error" -> off|>] &]
