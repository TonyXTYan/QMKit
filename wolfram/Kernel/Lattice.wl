(* ::Package:: *)

(* A particle in a sine-squared lattice, in the plane waves k + 2 Pi j/d with |j| up to 12. *)

waves = Range[-12, 12];

(* The 10^-9 keeps rounding from putting -Pi/d at the other edge of the zone, where its plane waves are numbered one further on. *)
(* The lowest `count` levels at one crystal momentum: the wavenumbers of the plane waves, the energies, and the states in rows. *)
fold[p_, k_] := With[{G = N[2 Pi/p["d"]]}, k - G Floor[k/G + 1/2 + 1.*^-9]]
bands[p_, k_, count_] := Module[{q = fold[p, k] + waves N[2 Pi/p["d"]], found, order},
  found = Eigensystem[DiagonalMatrix[(p["hbar"] q)^2/(2 p["m"]) + p["depth"]/2] - N[p["depth"]]/4 (DiagonalMatrix[ConstantArray[1., 24], 1] + DiagonalMatrix[ConstantArray[1., 24], -1])];
  order = Take[Ordering[First[found]], count];
  {q, found[[1, order]], found[[2, order]]}]

defineObject[LatticeOptical, {"depth", "d" -> 1, Splice[masses]}, "the lattice V = depth Sin[Pi x/d]^2. Bands count from 0.",
  Module[{p = #, middle, edge},
    nonnegative[p, "depth"]; positive[p, "d", "m", "hbar"]; known[p, "depth", "d", "m", "hbar"];
    middle = bands[p, 0., 1][[2]]; edge = bands[p, N[Pi/p["d"]], 2][[2]];
    Join[p, <|"recoil" -> Pi^2 p["hbar"]^2/(2 p["m"] p["d"]^2), "width" -> First[edge] - First[middle], "gap" -> edge[[2]] - edge[[1]]|>]] &]
member[LatticeOptical, "potential", {"x"}, #depth Sin[Pi #x/#d]^2 &]
member[LatticeOptical, "energy", {"k", "band" -> 0}, Module[{p = #}, within[p, "band", 0, 12];
  over[bands[p, N[#], p["band"] + 1][[2, p["band"] + 1]] &, p["k"]]] &]
(* The state's mean momentum over the mass. *)
member[LatticeOptical, "velocity", {"k", "band" -> 0}, Module[{p = #}, within[p, "band", 0, 12];
  over[With[{found = bands[p, N[#], p["band"] + 1]}, p["hbar"]/p["m"] found[[1]] . found[[3, p["band"] + 1]]^2] &, p["k"]]] &]
pull[force_] := If[TrueQ[force == 0], refuse["force must not be zero"], Abs[force]]
member[LatticeOptical, "bloch_period", {"force"}, 2 Pi #hbar/(pull[#force] #d) &]
member[LatticeOptical, "swing", {"force"}, #width/pull[#force] &]
member[LatticeOptical, "zener", {"force"}, Exp[-#gap^2 #m #d/(4 #hbar^2 pull[#force])] &]

(* Every crystal momentum on a grid: its wavenumber, the places of its plane waves on the grid's k, and which of them there are. *)
cells[p_, grid_] := Module[{M, n = grid["n"], at},
  If[Head[grid] =!= GridPeriodic, refuse["lattice states need a periodic grid"]];
  M = Round[grid["length"]/p["d"]];
  If[M < 1 || Abs[grid["length"]/p["d"] - M] > 10^-9 M, refuse["the grid must hold a whole number of lattice periods"]];
  Table[at = r + Quotient[n, 2] + 1 + M waves; {r grid["dk"], at, Flatten[Position[at, _?(1 <= # <= n &), {1}]]}, {r, -Quotient[M, 2], M - Quotient[M, 2] - 1}]]
member[LatticeOptical, "packet", {"grid", "x0" -> 0, "sigma" -> 1, "k0" -> 0, "band" -> 0}, Module[{p = #, phi, c, all},
  positive[p, "sigma"]; within[p, "band", 0, 12];
  all = cells[p, p["grid"]];
  phi = ConstantArray[0. I, p["grid"]["n"]];
  Do[With[{k = cell[[1]], on = cell[[3]]},
    c = bands[p, k, p["band"] + 1][[3, p["band"] + 1]];
    c = c Sign[SelectFirst[c, Abs[#] > 10^-6 Max[Abs[c]] &]];
    phi[[cell[[2, on]]]] = Exp[-(p["sigma"] fold[p, k - p["k0"]])^2 - I k p["x0"]] c[[on]]], {cell, all}];
  p["grid"]["normalize", p["grid"]["from_k", phi]]] &]
member[LatticeOptical, "populations", {"psi", "grid", "count" -> 3}, Module[{p = #, phi},
  within[p, "count", 1, 13];
  phi = p["grid"]["to_k", p["psi"]];
  p["grid"]["dk"] Total[Function[cell, If[cell[[3]] === {}, ConstantArray[0., p["count"]], abs2[bands[p, cell[[1]], p["count"]][[3, All, cell[[3]]]] . phi[[cell[[2, cell[[3]]]]]]]]] /@ cells[p, p["grid"]]]] &]
