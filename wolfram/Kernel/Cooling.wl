(* ::Package:: *)

(* Atoms in six beams of light and a quadrupole field. The atom has one state below and three above, m = -1, 0 and 1. *)

defineObject[CoolingTrap, {"detuning", "saturation", "gradient" -> 0, "waist" -> Infinity, "moment" -> 1, "gamma" -> 1, "k" -> 1, "hbar" -> 1},
  "six beams of light, each with this saturation and detuned by the light's frequency less the atoms', and a field moment gradient (-x/2, -y/2, z).",
  Function[p, Module[{d = p["detuning"]/p["gamma"], full, damping},
    positive[p, "saturation", "gamma", "k", "hbar"];
    If[p["waist"] =!= Infinity, positive[p, "waist"]];
    Scan[If[wrong[p[#], Element[#, Reals] &], refuse[#, " must be a finite number, got ", p[#]]] &, {"detuning", "gradient", "moment"}];
    full = 1 + 6 p["saturation"] + 4 d^2;
    damping = -8 p["hbar"] p["k"]^2 p["saturation"] d/full^2;
    Join[p, <|"damping" -> damping, "stiffness" -> damping p["moment"] p["gradient"]/(p["hbar"] p["k"]),
      "kT" -> If[NumericQ[d] && d >= 0, Infinity, -p["hbar"] p["gamma"] full/(8 d)]|>]]]]

triple[p_, name_] := If[MatchQ[p[name], {_, _, _}] && NoneTrue[p[name], wrong[#, Element[#, Reals] &] &], p[name], refuse[name, " must have three parts, got ", p[name]]]

(* The photons a unit of time from the beams that push along +x, -x, +y, -y, +z and -z. *)
member[CoolingTrap, "rates", {"position", "velocity"}, Function[p, Module[{at = triple[p, "position"], v = triple[p, "velocity"], shift, field, size, parts, wide},
  shift = p["moment"] p["gradient"]/(p["hbar"] p["gamma"]);
  field = shift at {-1/2, -1/2, 1};
  size = Sqrt[field . field];
  parts = Table[Module[{bright, along, turn, seen},
      bright = p["saturation"] If[p["waist"] === Infinity, 1, Exp[-2 (at . at - at[[axis]]^2)/p["waist"]^2]];
      along = If[TrueQ[size == 0], Boole[axis == 3], field[[axis]]/size];
      turn = If[axis == 3, along, -along]; (* the light on the axis of the coils turns the other way *)
      seen = (p["detuning"] - sign p["k"] v[[axis]])/p["gamma"];
      {{bright (1 + sign turn)^2/4, seen - size}, {bright (1 - along^2)/2, seen}, {bright (1 - sign turn)^2/4, seen + size}}],
    {axis, 3}, {sign, {1, -1}}];
  parts = Flatten[parts, 1]; (* for each beam, how much light and its detuning in linewidths, line by line *)
  wide = 1 + Total[parts[[All, All, 1]], 2]/2;
  Table[p["gamma"]/2 Total[Function[{s, d}, s/(1 + Total[#1/(1 + 4 (d - #2)^2/wide) & @@@ Flatten[parts, 1]] + 4 d^2)] @@@ beam], {beam, parts}]]]]
member[CoolingTrap, "force", {"position", "velocity"}, #hbar #k (#[[1]] - #[[2]] & /@ Partition[#self["rates", #position, #velocity], 2]) &]

define[CoolingColdest, {"saturation" -> 0, "gamma" -> 1, "hbar" -> 1}, "the detuning at which the kT of a CoolingTrap is lowest for this saturation, and that lowest value.",
  (positive[#, "gamma", "hbar"]; nonnegative[#, "saturation"];
   With[{wide = Sqrt[1 + 6 #saturation]}, <|"detuning" -> -#gamma wide/2, "kT" -> #hbar #gamma wide/2|>]) &]
