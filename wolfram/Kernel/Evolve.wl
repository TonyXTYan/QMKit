(* ::Package:: *)

(* Strang splitting: half the potential, all of the kinetic energy, half the potential. One stepper for both grids. *)

wavenumbers[g_] := RotateLeft[g["k"], Quotient[g["n"], 2]]
freeTurn[g_, p_] := Exp[-I p["hbar"] wavenumbers[g]^2 p["dt"]/(2 p["m"])]

(* e^(-i dt (p - A)^2/(2 m hbar)) along the rows of A: undo the gauge, turn every wavenumber, put the gauge back. The gauge has to be periodic,
   so it is the running integral of A less its mean, and the mean shifts the momentum. *)
along[g_, A_, dt_, p_] := Module[{next, link, mean, run},
  next[j_] := RotateLeft[A, {0, j}];
  link = g["dx"] (13 (A + next[1]) - next[-1] - next[2])/24;
  mean = Total[link, {2}]/g["length"];
  run = (Accumulate /@ link) - link - KroneckerProduct[mean, g["dx"] Range[0, g["n"] - 1]];
  {Exp[I run/p["hbar"]], Exp[-I (ConstantArray[p["hbar"] wavenumbers[g], Length[A]] - mean)^2 dt/(2 p["m"] p["hbar"])]}]
rows[f_, psi_] := f[#, FourierParameters -> {1, -1}] & /@ psi
turnRows[psi_, {gauge_, turn_}] := gauge rows[InverseFourier, turn rows[Fourier, Conjugate[gauge] psi]]

stepper[p_] := Module[{grid = p["grid"], fit, flat},
  positive[p, "m", "hbar"];
  If[Not[NumericQ[p["g"]]], refuse["g must be a number, got ", p["g"]]];
  fit[f_] := N[fits[<|"shape" -> Lookup[First[grid], "shape", {grid["n"]}]|>, f]];
  flat = Join[p, <|"half" -> halfTurnOf[p, fit[p["V"]]], "mask" -> If[p["mask"] === None, None, fit[p["mask"]]]|>];
  Append[KeyDrop[flat, {"V", "A"}], "kinetic" -> Which[
    Head[grid] === GridPeriodic, free[freeTurn[grid, p]],
    p["A"] === None, free[KroneckerProduct[freeTurn[grid["gx"], p], freeTurn[grid["gy"], p]]],
    True, If[Not[ListQ[p["A"]] && Length[p["A"]] == 2], refuse["A is a pair of arrays"]];
      bent[along[grid["gx"], Transpose[fit[p["A"][[1]]]], p["dt"]/2, p], along[grid["gy"], fit[p["A"][[2]]], p["dt"], p]]]]]

halfTurnOf[p_, V_] := Exp[-I V p["dt"]/(2. p["hbar"])]

kinetic[psi_, free[turn_]] := InverseFourier[turn Fourier[psi]]
kinetic[psi_, bent[x_, y_]] := Transpose[turnRows[Transpose[turnRows[Transpose[turnRows[Transpose[psi], x]], y]], x]]

(* Half a step of V + g |psi|^2. It turns phases only, so |psi|^2 is the same all along it. *)
halfStep[psi_, p_] := If[p["g"] == 0, p["half"] psi, p["half"] Exp[-I N[p["g"] p["dt"]/(2 p["hbar"])] abs2[psi]] psi]

evolve[p_] := Module[{psi, lost = p["absorbed"], mask = p["mask"], gone},
  whole[p, 1, "steps"]; known[p, "steps"];
  With[{shape = <|"shape" -> Dimensions[p["half"]]|>},
    psi = N[fits[shape, p["psi"]]];
    If[lost =!= None, lost = N[fits[shape, lost]]]];
  gone = If[mask === None || lost === None, None, 1 - mask^2];
  Do[
    psi = halfStep[kinetic[halfStep[psi, p], p["kinetic"]], p];
    If[gone =!= None, lost += abs2[psi] gone];
    If[mask =!= None, psi = psi mask],
    p["steps"]];
  If[lost === None, psi, {psi, lost}]]

defineObject[Evolve1DSplitStep, {"grid", "V", "dt", Splice[masses], "mask" -> None, "g" -> 0},
  "a stepper on a periodic grid: stepper[\"step\", psi, steps] evolves a state, in V + g |psi|^2.",
  (If[Head[#grid] =!= GridPeriodic, refuse["a split step needs a periodic grid"]]; stepper[Append[#, "A" -> None]]) &]
defineObject[Evolve2DSplitStep, {"grid", "V", "dt", Splice[masses], "mask" -> None, "A" -> None, "g" -> 0},
  "a stepper on a two-dimensional grid, in V + g |psi|^2, with the vector potential A, a pair of arrays, if there is one.",
  (If[Head[#grid] =!= Grid2DPeriodic, refuse["Evolve2D needs a Grid2DPeriodic"]];
    If[Not[AllTrue[#grid["shape"], # >= 2 && IntegerQ[Log2[#]] &]], refuse["Evolve2D needs a power of two along each axis, got ", #grid["shape"]]];
    stepper[#]) &]
(* With an array for "absorbed" the answer is {psi, absorbed}: the density that the mask has taken out, added to what was there. *)
Scan[member[#, "step", {"psi", "steps" -> 1, "absorbed" -> None}, evolve] &, {Evolve1DSplitStep, Evolve2DSplitStep}]
(* The same steps in another potential. *)
member[Evolve2DSplitStep, "potential", {"V"}, Evolve2DSplitStep[Append[KeyDrop[#, {"self", "V"}], "half" -> halfTurnOf[#, N[fits[First[#grid], #V]]]]] &]

(* One wave for each of a few levels, which V mixes at every place. Its entries are numbers, or lists with one value per grid point. *)
defineObject[Evolve1DCoupled, {"grid", "V", "dt", "g" -> 0, Splice[masses], "mask" -> None},
  "a stepper for one wave on each of a few levels: V is a matrix whose entries are numbers or lists over the grid, and g weighs the density of all of them together.",
  Module[{p = #, n, levels, at},
    If[Head[p["grid"]] =!= GridPeriodic, refuse["a split step needs a periodic grid"]];
    n = p["grid"]["n"]; levels = If[ListQ[p["V"]], Length[p["V"]], 0];
    If[levels == 0 || Not[AllTrue[p["V"], ListQ[#] && Length[#] == levels &]], refuse["V must have as many entries in each row as it has rows"]];
    at = Map[Which[NumericQ[#], ConstantArray[#, n], VectorQ[#, NumericQ] && Length[#] == n, #, True,
      refuse["each entry of V must be a number or one value per grid point (", n, ")"]] &, p["V"], {2}];
    at = N[Transpose[at, {2, 3, 1}]];                              (* a matrix for each place *)
    If[Max[Abs[at - Conjugate[Transpose[at, {1, 3, 2}]]]] > 10^-10 Max[Abs[at]], refuse["V must be Hermitian"]];
    Join[KeyDrop[p, "V"], First[Evolve1DSplitStep[p["grid"], ConstantArray[0, n], p["dt"], p["m"], p["hbar"], p["mask"], p["g"]]],
      <|"levels" -> levels, "half" -> Transpose[MatrixExp[-I N[p["dt"]/(2 p["hbar"])] #] & /@ at, {3, 1, 2}]|>]] &]
halfTurn[psi_, p_] := Module[{out = Total[p["half"] ConstantArray[psi, Length[psi]], {2}]},
  If[p["g"] == 0, out, (Exp[-I N[p["g"] p["dt"]/(2 p["hbar"])] Total[abs2[psi]]] #) & /@ out]]
member[Evolve1DCoupled, "step", {"psi", "steps" -> 1}, Module[{p = #, psi},
  whole[p, 1, "steps"]; known[p, "steps"];
  If[Dimensions[p["psi"]] =!= {p["levels"], p["grid"]["n"]}, refuse["psi must hold ", p["levels"], " waves of ", p["grid"]["n"], " values"]];
  psi = N[p["psi"]];
  Do[
    psi = halfTurn[kinetic[#, p["kinetic"]] & /@ halfTurn[psi, p], p];
    If[p["mask"] =!= None, psi = (p["mask"] #) & /@ psi],
    p["steps"]];
  psi] &]

edgeMask[grid_, width_] := Module[{x = grid["x"], left, right},
  If[Not[TrueQ[width > 0]], refuse["width must be positive, got ", width]];
  left = First[x]; right = left + grid["length"];
  Cos[N[Pi]/2 Clip[1 - MapThread[Min, {x - left, right - x}]/width, {0, 1}]]^(1/8)]
define[Evolve1DAbsorbingMask, {"grid", "width"}, "a mask that is 1 inside and falls to 0 across a layer of this width at each end.",
  edgeMask[#grid, #width] &]
define[Evolve2DAbsorbingMask, {"grid", "width"}, "the product of the masks of the two axes; width is a pair or one number.",
  KroneckerProduct @@ MapThread[edgeMask, {{#grid["gx"], #grid["gy"]}, both[#width, "width"]}] &]
define[Evolve2DFluxTube, {"grid", "flux", "radius", "center" -> 0, "hbar" -> 1},
  "the vector potential of a straight tube of flux, in units of h/q: a pair for A.",
  Module[{p = #, x, y, w, center = both[#center, "center"]},
    positive[p, "radius", "hbar"];
    {x, y} = mesh[p["grid"]["x"] - center[[1]], p["grid"]["y"] - center[[2]]];
    w = p["hbar"] p["flux"]/Clip[x^2 + y^2, {p["radius"]^2, Infinity}];
    {-w y, w x}] &]
