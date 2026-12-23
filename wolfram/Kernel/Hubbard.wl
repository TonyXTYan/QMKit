(* ::Package:: *)

(* Bosons that hop between a few sites and repel each other there. The ground state and the evolution are numerical; what is read off a state
   is exact if the state is. *)

(* All ways to put the atoms on the sites, those with the most on the first site first. *)
occupations[atoms_, 1] := {{atoms}}
occupations[atoms_, sites_] := Join @@ Table[Prepend[#, n] & /@ occupations[atoms - n, sites - 1], {n, atoms, 0, -1}]
(* The matrix of a_i* a_j for two different sites. *)
hop[states_, place_, i_, j_] := With[{from = Flatten[Position[states[[All, j]], _?Positive]]},
  SparseArray[Table[With[{after = states[[k]] + UnitVector[Length[states[[k]]], i] - UnitVector[Length[states[[k]]], j]},
    {place[after], k} -> Sqrt[states[[k, j]] after[[i]]]], {k, from}], {1, 1} Length[states]]]

defineObject[HubbardChain, {"atoms", "sites", "J" -> 1, "U" -> 0, "ring" -> False, "hbar" -> 1},
  "bosons on a row of sites, or on a ring: they hop with strength J and repel each other with U. \"states\" lists how many are on each site.",
  Module[{p = #, states, place, bonds, h},
    whole[p, 1, "atoms", "sites"]; known[p, "atoms", "sites", "J", "U", "hbar"]; positive[p, "hbar"]; nonnegative[p, "J"];
    If[p["sites"] > 200, refuse["at most 200 sites, got ", p["sites"]]];
    If[Binomial[p["atoms"] + p["sites"] - 1, p["atoms"]] > 10000, refuse["more than 10000 states"]];
    states = occupations[p["atoms"], p["sites"]]; place = AssociationThread[states, Range[Length[states]]];
    bonds = Table[{i, i + 1}, {i, p["sites"] - 1}];
    If[TrueQ[p["ring"]] && p["sites"] > 2, AppendTo[bonds, {p["sites"], 1}]];
    h = DiagonalMatrix[SparseArray[N[p["U"]]/2 Total[states (states - 1), {2}]], 0, {1, 1} Length[states]];
    Do[With[{one = N[p["J"]] hop[states, place, Sequence @@ bond]}, h -= one + Transpose[one]], {bond, bonds}];
    Join[p, <|"states" -> states, "place" -> place, "H" -> h|>]] &]
fitting[p_] := amplitudes[p["psi"], "psi", Length[p["states"]]]
weights[p_] := With[{w = abs2 /@ fitting[p]}, w/Total[w]]
(* Lanczos, from the even sum of all states: with J > 0 the ground state is positive everywhere, so that sum has something of it. *)
member[HubbardChain, "ground", {}, Module[{h = #H, size = Length[#states], basis, along = {}, beside = {}, w, rest, values, vectors, psi, reach},
  basis = {ConstantArray[1./Sqrt[size], size]};
  reach = Max[Abs[Diagonal[h]]] + 4. #J #atoms;
  While[True,
    w = h . Last[basis]; AppendTo[along, w . Last[basis]];
    Do[w -= (basis . w) . basis, 2];
    rest = Norm[w];
    {values, vectors} = Eigensystem[If[Length[along] == 1, {along}, DiagonalMatrix[along] + DiagonalMatrix[beside, 1] + DiagonalMatrix[beside, -1]]];
    With[{k = First[Ordering[values]]}, {values, vectors} = {values[[k]], vectors[[k]]}];
    If[rest Abs[Last[vectors]] <= 10^-15 reach || Length[basis] == size, Break[]];
    AppendTo[beside, rest]; AppendTo[basis, w/rest]];
  psi = Normalize[vectors . basis];
  <|"energy" -> values, "psi" -> psi Sign[Total[psi]]|>] &]
member[HubbardChain, "evolve", {"psi", "t"}, Module[{p = #, psi = N[fitting[#]], middle, less, rate, at},
  If[Not[VectorQ[Flatten[{p["t"]}], NumericQ]], refuse["t must be a number or a list of numbers"]];
  middle = Mean[MinMax[Diagonal[p["H"]]]];
  less = -I (p["H"] - middle IdentityMatrix[Length[psi], SparseArray])/N[p["hbar"]];
  rate = Max[Total[Abs[less], {2}]];
  at[t_] := With[{parts = Ceiling[rate Abs[t]/3]}, Exp[-I middle t/N[p["hbar"]]] Nest[Total[terms[less . # &, #, t/parts]] &, psi, parts]];
  over[at, N[p["t"]]]] &]
member[HubbardChain, "numbers", {"psi"}, weights[#] . #states &]
member[HubbardChain, "variance", {"psi"}, With[{w = weights[#], n = #states}, w . n^2 - (w . n)^2] &]
coherences[p_] := Module[{psi = fitting[p], n = p["sites"], all, out},
  all = Total[abs2 /@ psi]; out = DiagonalMatrix[weights[p] . p["states"]];
  Do[out[[i, j]] = Conjugate[psi] . hop[p["states"], p["place"], i, j] . psi/all; out[[j, i]] = Conjugate[out[[i, j]]], {i, n}, {j, i - 1}];
  out]
member[HubbardChain, "coherence", {"psi"}, coherences]
member[HubbardChain, "momentum", {"psi", "k"}, With[{c = coherences[#], n = Range[#sites]},
  over[Function[k, With[{turn = Exp[I k n]}, real[turn . c . (turn /. Complex[x_, y_] :> Complex[x, -y])]/Length[n]]], #k]] &]
define[HubbardLobe, {"mu", "filling" -> 1},
  "the largest zJ/U at which a lattice is a Mott insulator with so many atoms on each site, in mean field, for mu in units of U.",
  With[{n = #filling}, whole[#, 1, "filling"];
    over[Function[mu, If[NumericQ[mu] && Not[TrueQ[n - 1 <= mu <= n]], 0, (n - mu) (mu - n + 1)/(1 + mu)]], #mu]] &]
