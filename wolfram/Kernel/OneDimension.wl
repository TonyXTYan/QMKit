(* ::Package:: *)

(* Wells, scattering, packets, superpositions and eigenstates in one dimension. Exact input gives exact results wherever there is a closed form. *)

masses = {"m" -> 1, "hbar" -> 1};

(* -- wells -- *)

defineObject[WellsInfinite, {"L", Splice[masses]}, "the well with V = 0 on 0 < x < L and walls outside. Levels count from 1.",
  (positive[#, "L", "m", "hbar"]; Append[#, "n_min" -> 1]) &]
member[WellsInfinite, "k", {"n"}, (whole[#, 1, "n"]; #n Pi/#L) &]
member[WellsInfinite, "energy", {"n"}, (whole[#, 1, "n"]; #n^2 Pi^2 #hbar^2/(2 #m #L^2)) &]
member[WellsInfinite, "psi", {"n", "x"}, Module[{p = #},
  whole[p, 1, "n"];
  over[Piecewise[{{Sqrt[2/p["L"]] Sin[p["n"] Pi #/p["L"]], 0 < # < p["L"]}}] &, p["x"]]] &]
member[WellsInfinite, "mean_x", {"n"}, (whole[#, 1, "n"]; #L/2) &]
member[WellsInfinite, "sigma_x", {"n"}, (whole[#, 1, "n"]; #L Sqrt[1/12 - 1/(2 #n^2 Pi^2)]) &]
member[WellsInfinite, "sigma_p", {"n"}, (whole[#, 1, "n"]; #n Pi #hbar/#L) &]
member[WellsInfinite, "x_matrix", {"i", "j"}, (whole[#, 1, "i", "j"];
  Piecewise[{{#L/2, #i == #j}, {0, Mod[#i + #j, 2] == 0}}, -8 #L #i #j/(Pi^2 (#i^2 - #j^2)^2)]) &]

(* The matching conditions of both parities are one: with gamma = gamma0 Sin[u], gamma0 Sin[u] + u = n Pi/2, whose left side only rises. *)
defineObject[WellsFinite, {"V0", "a", Splice[masses]}, "the well with V = -V0 on -a < x < a and 0 outside. Its bound states count from 1.",
  Module[{p = #, gamma0, digits, states},
    positive[p, "V0", "a", "m", "hbar"];
    gamma0 = p["a"] Sqrt[2 p["m"] p["V0"]]/p["hbar"];
    If[Not[NumericQ[gamma0]], refuse["the bound states of a finite well need numbers"]];
    digits = Replace[Precision[gamma0], Infinity -> MachinePrecision];
    states = Table[
      With[{u = root[N[gamma0, digits] Sin[#] + # - n Pi/2 &, 0, Pi/2, digits]},
        <|"n" -> n, "parity" -> If[OddQ[n], "even", "odd"], "E" -> -p["V0"] Cos[u]^2, "gamma" -> gamma0 Sin[u],
          "l" -> gamma0 Sin[u]/p["a"], "kappa" -> gamma0 Cos[u]/p["a"]|>],
      {n, Ceiling[2 gamma0/Pi]}];
    Join[p, <|"n_min" -> 1, "gamma0" -> gamma0, "count" -> Length[states], "bound_states" -> states|>]] &]
bound[p_] := If[IntegerQ[p["n"]] && 1 <= p["n"] <= p["count"], p["bound_states"][[p["n"]]],
  refuse["the well has ", p["count"], " bound states, asked for n = ", p["n"]]]
member[WellsFinite, "energy", {"n"}, bound[#]["E"] &]
member[WellsFinite, "psi", {"n", "x"}, Module[{p = #, s = bound[#], a = #a, l, kappa, wave, sign, edge, size},
  {l, kappa} = {s["l"], s["kappa"]};
  {wave, sign} = If[s["parity"] === "even", {Cos, 1 &}, {Sin, Sign}];
  edge = wave[l a];
  size = 1/Sqrt[a + If[s["parity"] === "even", 1, -1] Sin[2 l a]/(2 l) + edge^2/kappa];
  over[Piecewise[{{size wave[l #], -a < # < a}}, size sign[#] edge Exp[-kappa (Abs[#] - a)]] &, p["x"]]] &]

defineObject[WellsHarmonic, {"omega", Splice[masses]}, "the oscillator with V = m omega^2 x^2/2. Levels count from 0.",
  (positive[#, "omega", "m", "hbar"]; Join[#, <|"n_min" -> 0, "x0" -> Sqrt[#hbar/(#m #omega)]|>]) &]
member[WellsHarmonic, "energy", {"n"}, (whole[#, 0, "n"]; #hbar #omega (#n + 1/2)) &]
member[WellsHarmonic, "psi", {"n", "x"}, (whole[#, 0, "n"]; With[{n = #n, x0 = #x0, xi = #x/#x0},
  If[IntegerQ[n] && machine[x0, xi],
    climb[n, 1. + 0. xi, -xi^2/2, Function[{j, last, now}, Sqrt[2./j] xi now - Sqrt[(j - 1.)/j] last]]/Sqrt[Sqrt[Pi] x0],
    HermiteH[n, xi] Exp[-xi^2/2]/Sqrt[Sqrt[Pi] x0 2^n n!]]]) &]
member[WellsHarmonic, "mean_x", {"n"}, (whole[#, 0, "n"]; 0) &]
member[WellsHarmonic, "sigma_x", {"n"}, (whole[#, 0, "n"]; #x0 Sqrt[#n + 1/2]) &]
member[WellsHarmonic, "sigma_p", {"n"}, (whole[#, 0, "n"]; #hbar/#x0 Sqrt[#n + 1/2]) &]
member[WellsHarmonic, "x_matrix", {"i", "j"}, (whole[#, 0, "i", "j"]; Piecewise[{{#x0 Sqrt[Max[#i, #j]/2], Abs[#i - #j] == 1}}]) &]

(* -- scattering -- *)

(* Sinc is smooth through 0 and real for an imaginary argument, so one formula covers energies below, at and above the top. *)
defineObject[ScatterBarrier, {"V0", "a", Splice[masses]}, "the barrier with V = V0 on 0 < x < a.", (positive[#, "V0", "a", "m", "hbar"]; #) &]
member[ScatterBarrier, "T", {"E"}, (positive[#, "E"];
  1/(1 + #m #V0^2 #a^2/(2 #hbar^2 #E) real[Sinc[#a Sqrt[2 #m (#E - #V0)]/#hbar]^2])) &]
member[ScatterBarrier, "T_wide", {"E"}, (positive[#, "E"]; If[TrueQ[#E >= #V0], refuse["T_wide needs E < V0"]];
  16 #E (#V0 - #E)/#V0^2 Exp[-2 #a Sqrt[2 #m (#V0 - #E)]/#hbar]) &]

defineObject[ScatterWell, {"V0", "a", Splice[masses]}, "the well with V = -V0 on -a < x < a, for a particle that passes.",
  (positive[#, "V0", "a", "m", "hbar"]; #) &]
member[ScatterWell, "T", {"E"}, (positive[#, "E"];
  1/(1 + #V0^2 Sin[2 #a Sqrt[2 #m (#E + #V0)]/#hbar]^2/(4 #E (#E + #V0)))) &]

defineObject[ScatterStep, {"V0", Splice[masses]}, "the step with V = V0 for x > 0.", (positive[#, "m", "hbar"]; #) &]
member[ScatterStep, "T", {"E"}, (positive[#, "E"];
  Piecewise[{{4 Sqrt[#E] Sqrt[#E - #V0]/(Sqrt[#E] + Sqrt[#E - #V0])^2, #E > #V0}}]) &]

Scan[member[#, "R", {"E"}, 1 - #self["T", #E] &] &, {ScatterBarrier, ScatterWell, ScatterStep}]

(* Value and slope a distance d on, in a region with the wavenumber q. *)
carry[q_, d_] := {{Cos[q d], d Sinc[q d]}, {-q Sin[q d], Cos[q d]}}

defineObject[ScatterPiecewise, {"edges", "V", Splice[masses]},
  "the general solver: V[[j]] on region j, the regions parted by the ascending edges.",
  (positive[#, "m", "hbar"];
    If[Not[ListQ[#edges] && ListQ[#V] && Length[#edges] >= 1 && Length[#V] == Length[#edges] + 1],
      refuse["need at least one edge and one value of V more than edges"]];
    If[Not[TrueQ[Less @@ #edges]], refuse["edges must be strictly increasing"]];
    N[#]) &]
defineObject[ScatterSolution, {"r", "t", "T", "R", "edges", "q", "starts"}, "a scattering state.", # &]
member[ScatterPiecewise, "solve", {"E"}, Module[{p = #, e, q, k, out, steps, m, top, r, t, starts},
  If[Not[TrueQ[p["E"] > First[p["V"]]]], refuse["E must be above the potential on the incident (left) side"]];
  e = p["edges"];
  q = Sqrt[2 p["m"] (p["E"] - p["V"]) + 0. I]/p["hbar"];
  {k, out} = {Re[First[q]], Last[q]};
  steps = MapThread[carry, {q[[2 ;; -2]], Differences[e]}];
  m = Fold[#2 . #1 &, N[IdentityMatrix[2]], steps];
  top = I out m[[1, 1]] + out k m[[1, 2]] - m[[2, 1]] + I k m[[2, 2]];
  r = (m[[2, 1]] + I k m[[2, 2]] - I out m[[1, 1]] + out k m[[1, 2]])/top;
  (* t straight from the matching conditions, whose determinant is 1, not from the state carried through, which cancels under a barrier. *)
  t = 2 I k/top;
  starts = FoldList[#2 . #1 &, {1 + r, I k (1 - r)}, steps];
  ScatterSolution[<|"r" -> r, "t" -> t, "T" -> If[p["E"] > Last[p["V"]], Re[out]/k Abs[t]^2, 0.], "R" -> Abs[r]^2,
    "edges" -> e, "q" -> q, "starts" -> starts|>]] &]
member[ScatterSolution, "psi", {"x"}, Module[{p = #, e = #edges, q = #q},
  over[Function[x, Module[{j = Count[e, edge_ /; edge <= x]},
    Which[
      j == 0, Exp[I Re[First[q]] (x - First[e])] + p["r"] Exp[-I Re[First[q]] (x - First[e])],
      j == Length[e], p["t"] Exp[I Last[q] (x - Last[e])],
      True, First[carry[q[[j + 1]], x - e[[j]]] . p["starts"][[j]]]]]], p["x"]]] &]

(* -- packets and Fourier pairs -- *)

defineObject[PacketsFreeGaussian, {"sigma0", "x0" -> 0, "k0" -> 0, Splice[masses]},
  "a free packet whose density has the standard deviation sigma0 at t = 0, round x0, with the mean wavenumber k0.",
  (positive[#, "sigma0", "m", "hbar"]; Append[#, "sigma_k" -> 1/(2 #sigma0)]) &]
member[PacketsFreeGaussian, "mean_x", {"t" -> 0}, #x0 + #hbar #k0 #t/#m &]
member[PacketsFreeGaussian, "sigma", {"t" -> 0}, #sigma0 Sqrt[1 + (#hbar #t/(2 #m #sigma0^2))^2] &]
member[PacketsFreeGaussian, "psi", {"x", "t" -> 0}, With[{s2 = #sigma0^2 + I #hbar #t/(2 #m)},
  Sqrt[#sigma0]/((2 Pi)^(1/4) Sqrt[s2]) Exp[I #k0 (#x - #x0) - I #hbar #k0^2 #t/(2 #m) - (#x - #x0 - #hbar #k0 #t/#m)^2/(4 s2)]] &]
member[PacketsFreeGaussian, "density", {"x", "t" -> 0}, With[{s = #self["sigma", #t]},
  Exp[-(#x - #self["mean_x", #t])^2/(2 s^2)]/(Sqrt[2 Pi] s)] &]
member[PacketsFreeGaussian, "phi", {"k", "t" -> 0},
  (2 #sigma0^2/Pi)^(1/4) Exp[-#sigma0^2 (#k - #k0)^2 - I #k #x0 - I #hbar #k^2 #t/(2 #m)] &]

defineObject[FourierBox, {"a"}, "the top hat 1/Sqrt[2 a] on -a < x < a.", (positive[#, "a"]; #) &]
member[FourierBox, "psi", {"x"}, Module[{a = #a}, over[Piecewise[{{1/Sqrt[2 a], -a < # < a}}] &, #x]] &]
member[FourierBox, "phi", {"k"}, Sqrt[#a/Pi] Sinc[#k #a] &]
member[FourierBox, "series_coeff", {"n", "L"}, (
  If[TrueQ[#L < 2 #a], refuse["the period L must cover the box, L >= 2a"]];
  If[wrong[#n, IntegerQ], refuse["n must be a whole number"]];
  Sqrt[2 Pi/#L] #self["phi", 2 Pi #n/#L]) &]

(* -- superpositions -- *)

defineObject[Superpose, {"basis", "coeffs", "normalize" -> True},
  "the superposition of a basis's lowest levels. The basis is anything that answers \"energy\", \"psi\" and \"hbar\", like a well.",
  Module[{p = #, c, first, energies, chances, mean},
    If[Not[VectorQ[p["coeffs"]]] || Total[abs2[p["coeffs"]]] === 0 || TrueQ[Total[abs2[p["coeffs"]]] == 0],
      refuse["need at least one non-zero coefficient"]];
    c = If[TrueQ[p["normalize"]], p["coeffs"]/Sqrt[Total[abs2[p["coeffs"]]]], p["coeffs"]];
    first = Replace[p["basis"]["n_min"], Except[_Integer] -> 1];
    energies = Table[p["basis"]["energy", n], {n, first, first + Length[c] - 1}];
    chances = abs2[c]; mean = Total[chances energies];
    <|"basis" -> p["basis"], "n_min" -> first, "coeffs" -> c, "probabilities" -> chances, "energies" -> energies, "mean_energy" -> mean,
      "delta_energy" -> Sqrt[Total[chances (energies - mean)^2]]|>] &]
turns[p_, t_] := p["coeffs"] Exp[-I p["energies"] t/p["basis"]["hbar"]]
levels[p_, x_] := Table[p["basis"]["psi", n, x], {n, p["n_min"], p["n_min"] + Length[p["coeffs"]] - 1}]
member[Superpose, "psi", {"x", "t" -> 0}, turns[#, #t] . levels[#, #x] &]
member[Superpose, "density", {"x", "t" -> 0}, abs2[#self["psi", #x, #t]] &]
member[Superpose, "psi_map", {"x", "t"}, With[{p = #}, (turns[p, #] & /@ p["t"]) . levels[p, p["x"]]] &]
member[Superpose, "mean_x", {"t" -> 0}, Module[{p = #, all, x},
  all = Range[p["n_min"], p["n_min"] + Length[p["coeffs"]] - 1];
  x = Outer[p["basis"]["x_matrix", #1, #2] &, all, all];
  (* A basis that has none leaves the name standing. *)
  If[Not[FreeQ[x, "x_matrix"]], refuse["mean_x needs a basis with x_matrix"]];
  real[Conjugate[turns[p, p["t"]]] . x . turns[p, p["t"]]]] &]
member[Superpose, "beat_period", {"m", "n"}, With[{gap = Abs[#basis["energy", #m] - #basis["energy", #n]]},
  If[TrueQ[gap == 0], refuse["equal energies have no beat"]]; 2 Pi #basis["hbar"]/gap] &]

(* -- eigenstates of any potential -- *)

sampled[p_] := (positive[p, "m", "hbar"];
  If[p["grid"]["kind"] =!= "dirichlet", refuse["Solve1D needs a Dirichlet grid"]];
  If[Dimensions[p["V"]] =!= {p["grid"]["n"]}, refuse["V must have one value per grid point (", p["grid"]["n"], ")"]];
  N[p["V"]])

define[Solve1DEigen, {"V", "grid", Splice[masses], "count" -> 5},
  "the lowest energies and states of V, a list of values on a Dirichlet grid, with the three-point stencil.",
  Module[{p = #, V = sampled[#], n = #grid["n"], dx = #grid["dx"], t, H, found, order},
    within[p, "count", 1, n];
    t = N[p["hbar"]^2/(2 p["m"] dx^2)];
    H = SparseArray[{Band[{1, 1}] -> V + 2 t, Band[{1, 2}] -> -t, Band[{2, 1}] -> -t}, {n, n}];
    (* All levels lie above the lowest value of V, so the nearest ones to a place just below it are the lowest. (A shift of 0 would count as none.) *)
    found = If[n <= 200 || 4 p["count"] > n, Eigensystem[Normal[H]],
      Eigensystem[H, p["count"], Method -> {"Arnoldi", "Shift" -> Min[V] - t/n^2, "Criteria" -> "Magnitude"}]];
    order = Take[Ordering[First[found]], p["count"]];
    <|"energies" -> found[[1, order]],
      "states" -> (# Sign[SelectFirst[#, Function[v, v^2 > 10^-12 Max[#^2]]]]/Sqrt[Total[#^2] dx] & /@ found[[2, order]])|>] &]

define[Solve1DShoot, {"V", "grid", "E", Splice[masses]},
  "the solution at the energy E that leaves the left wall with unit slope, by Numerov's rule, and its value at the right wall, \"mismatch\".",
  Module[{p = #, V = sampled[#], n = #grid["n"], dx = #grid["dx"], g, psi},
    g = 2 p["m"] (Join[{First[V]}, V, {Last[V]}] - p["E"])/p["hbar"]^2 dx^2/12;
    psi = ConstantArray[0., n + 2]; psi[[2]] = dx;
    Do[psi[[j + 1]] = (2 (1 + 5 g[[j]]) psi[[j]] - (1 - g[[j - 1]]) psi[[j - 1]])/(1 - g[[j + 1]]), {j, 2, n + 1}];
    <|"psi" -> psi[[2 ;; -2]], "mismatch" -> Last[psi]|>] &]

(* -- the ground state of a condensate, on a periodic grid -- *)

(* Conjugate gradients on the unit sphere, each step led by the energy's own curvature. *)
define[Solve1DCondensate, {"V", "grid", "g", Splice[masses]},
  "the state of least energy with g |psi|^2 added to V, a list of values on a periodic grid: psi, mu, energy, kinetic, potential and interaction.",
  Module[{g = N[#g], grid = #grid, V, n, dx, unitCost, W, K, H, inner, unit, smallest, psi, middle, far, before = None, least = Infinity, waited = 0,
      h, rho, a, q0, mu, r, size, shift, M, y, z, gain, d, u, e, start, q, slope, bend, lo, hi, kinetic, potential, interaction},
    positive[#, "m", "hbar"]; known[#, "g", "m", "hbar"];
    If[Head[grid] =!= GridPeriodic, refuse["a condensate needs a periodic grid"]];
    n = grid["n"]; dx = N[grid["dx"]]; V = N[fits[<|"n" -> n|>, #V]];
    If[n < 4, refuse["a condensate needs at least 4 points"]];
    If[n < 4 || Not[VectorQ[V, NumericQ]], refuse["V must have one finite value per grid point, 4 at least"]];
    unitCost = N[#hbar^2/(2 #m)]; W = V - Min[V];
    inner[x_, w_] := x . w dx; unit[x_] := x/Sqrt[inner[x, x]];
    K = With[{row = Re[InverseFourier[unitCost wavenumbers[grid]^2, FourierParameters -> {1, -1}]]}, Table[RotateRight[row, j], {j, 0, n - 1}]];
    H = K + DiagonalMatrix[W];
    smallest = unitCost/N[grid["length"]]^2;
    (* The start is what an even push everywhere makes of the empty system: it is large where a particle likes to be. *)
    psi = Quiet[LinearSolve[H + smallest IdentityMatrix[n], ConstantArray[1., n]], LinearSolve::luc];
    If[g < 0, (* drawn together at one place, or an even spread would never break up *)
      middle = First[MinimalBy[Flatten[Position[W, _?(# == 0 &)]], Abs[# - 1 - Quotient[n, 2]] &]];
      far = Abs[grid["x"] - grid["x"][[middle]]]; far = MapThread[Min, {far, grid["length"] - far}];
      psi = (1 - far/(4 grid["length"])) psi/Cosh[Clip[-g/(4 unitCost) far, {0, 300}]]]; (* the first factor breaks a tie also where g is tiny *)
    psi = unit[Abs[psi]];
    While[True,
      h = H . psi; rho = psi^2; a = inner[psi, h]; q0 = inner[rho, rho]; mu = a + g q0;
      r = h + (g rho - mu) psi; r -= inner[psi, r] psi;
      size = smallest + a + Abs[g] q0;
      shift = Max[Sqrt[inner[r, r]], 10^-12 size];
      While[M = H + DiagonalMatrix[If[g > 0, 3 g, g] rho - mu + shift]; Not[PositiveDefiniteMatrixQ[(M + Transpose[M])/2]], shift *= 4];
      {y, z} = Transpose[Quiet[LinearSolve[M, Transpose[{psi, r}]], LinearSolve::luc]];
      z -= inner[psi, z]/inner[psi, y] y; z -= inner[psi, z] psi;
      gain = inner[r, z];
      waited = If[gain < least/2, 0, waited + 1]; least = Min[least, gain];
      If[gain <= 10^-26 size || (waited >= 20 && gain <= 10^-16 size), Break[]];
      If[waited >= 500, refuse["no state of least energy was found"]];
      d = -z;
      If[before =!= None,
        d += Max[0, (gain - inner[before[[1]], z])/before[[2]]] before[[3]]; d -= inner[psi, d] psi;
        If[inner[d, r] >= 0, d = -z]];
      before = {r, gain, d}; u = unit[d];
      (* The energy along the great circle psi Cos + u Sin, and the lowest place on it. *)
      e = inner[u, H . u]; start = inner[u, r]; q = Table[inner[psi^(4 - j), u^j], {j, 4}];
      slope[t_] := With[{c = Cos[t], s = Sin[t]}, (e - a) c s + start (c^2 - s^2) +
        g (q[[1]] s^2 (1 - 4 c^2) + c s (3 q[[2]] (c^2 - s^2) - q0 c^2 + q[[4]] s^2) + q[[3]] s^2 (3 c^2 - s^2))];
      bend = e - a + g (3 q[[2]] - q0);
      {lo, hi} = {0., If[bend > 0, Min[-2 start/bend, 1.], 0.1]};
      While[slope[hi] < 0 && hi < Pi, {lo, hi} = {hi, 2 hi}];
      Do[With[{mid = (lo + hi)/2}, If[slope[mid] < 0, lo = mid, hi = mid]], 60];
      psi = unit[Cos[hi] psi + Sin[hi] u]];
    psi *= Sign[Total[psi]];
    kinetic = inner[psi, K . psi]; potential = inner[V, psi^2]; interaction = g/2 inner[psi^2, psi^2];
    <|"psi" -> psi, "mu" -> kinetic + potential + 2 interaction, "energy" -> kinetic + potential + interaction,
      "kinetic" -> kinetic, "potential" -> potential, "interaction" -> interaction|>] &]

(* -- the same on a plane, between walls of any shape -- *)

nearWall = 10.^-4; (* a point counts as at least this share of a step away from a wall *)

(* The lowest pairs of a symmetric matrix whose levels all lie above floor: from the whole of it if it is small, or else by Lanczos on the inverse, four
   vectors at a time. Eigensystem's own Arnoldi takes one at a time, and can miss the second of two states of one energy. *)
fromTheWhole[H_, count_] := Take[SortBy[Transpose[Eigensystem[Normal[H]]], First], count]
lowestPairs[H_, floor_, count_] /; Length[H] <= 400 || 4 count > Length[H] := fromTheWhole[H, count]
lowestPairs[H_, floor_, count_] := Module[{n = Length[H], solve, all, images = {}, last, new, w, s, off = 1.},
  solve = LinearSolve[H - floor IdentityMatrix[n, SparseArray]];
  last = all = BlockRandom[SeedRandom[1]; Orthogonalize[RandomReal[{-1, 1}, {4, n}]]];
  While[off > 10.^-9 && Length[all] + 8 <= n,
    new = Transpose[solve[Transpose[last]]]; images = Join[images, new];
    If[Length[all] >= 2 count + 16 && Divisible[Length[all], 8],
      {w, s} = Eigensystem[(# + Transpose[#])/2 &[all . Transpose[images]]];
      {w, s} = #[[Ordering[w, -count]]] & /@ {w, s};
      off = Max[Norm /@ (s . images - w (s . all))/w]];
    If[off > 10.^-9,
      Do[new -= (new . Transpose[all]) . all, 2]; (* twice for the sake of rounding *)
      last = Orthogonalize[new]; all = Join[all, last]]];
  (* With nearly as many vectors as points and still no answer, the whole of it is no more work. *)
  If[off > 10.^-9, fromTheWhole[H, count], SortBy[Transpose[{floor + 1/w, s . all}], First]]]

define[Solve2DEigen, {"V", "grid", "region" -> None, Splice[masses], "count" -> 5},
  "the lowest energies and states of V, an array on a periodic 2D grid, with the five-point stencil, where the array region is positive.",
  Module[{p = #, g = #grid, V, region, inside, bonds, diagonal, share, there, piece, pieces, found, psi},
    positive[p, "m", "hbar"];
    If[Head[g] =!= Grid2DPeriodic, refuse["Solve2D needs a Grid2DPeriodic"]];
    V = N[fits[First[g], p["V"]]];
    region = If[p["region"] === None, ConstantArray[1., g["shape"]], N[fits[First[g], p["region"]]]];
    (* The first point along each axis, on which the grid closes, is a wall. *)
    inside = UnitStep[-region]; inside = 1 - inside; inside[[1]] = 0 inside[[1]]; inside[[All, 1]] = 0;
    within[p, "count", 1, Total[inside, 2]];
    bonds = N[p["hbar"]^2/(2 p["m"])]/{g["dx"], g["dy"]}^2;
    diagonal = V;
    Do[
      there = RotateLeft[region, way UnitVector[2, axis]];
      share = MapThread[If[#1 == 1 && #3 <= 0, Max[#2/(#2 - #3), nearWall], 1.] &, {inside, region, there}, 2];
      diagonal += bonds[[axis]]/share, {axis, 2}, {way, {1, -1}}];
    pieces = MorphologicalComponents[inside, CornerNeighbors -> False];
    piece[k_] := Module[{at = Position[pieces, k], place, links, H, n},
      n = Length[at]; place = AssociationThread[at, Range[n]];
      links = Join @@ Table[With[{to = Lookup[place, Key[at[[q]] + UnitVector[2, axis]]]},
        If[IntegerQ[to], {{q, to} -> -bonds[[axis]], {to, q} -> -bonds[[axis]]}, {}]], {axis, 2}, {q, n}];
      H = SparseArray[Join[Table[{q, q} -> Extract[diagonal, at[[q]]], {q, n}], Flatten[links]], {n, n}];
      {#1, at, #2} & @@@ lowestPairs[H, Min[Extract[V, at]], Min[n, p["count"]]]];
    found = Take[SortBy[Join @@ Table[piece[k], {k, Max[pieces]}], First], p["count"]];
    <|"energies" -> found[[All, 1]],
      "states" -> Function[{energy, at, v}, psi = Normal[SparseArray[at -> v, g["shape"]]];
        psi Sign[SelectFirst[Flatten[psi], Function[u, u^2 > 10^-12 Max[v^2]]]]/Sqrt[Total[v^2] g["dA"]]] @@@ found|>] &]
