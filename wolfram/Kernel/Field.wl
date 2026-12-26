(* ::Package:: *)

(* A free real scalar field on a line: its waves, its particles and its vacuum. *)

defineObject[FieldScalar, {"mass" -> 0, "c" -> 1, "hbar" -> 1},
  "the field of particles with this mass, zero for those that travel at c; \"gap\", m c^2/hbar, is how fast it swings where a particle is at rest.",
  (positive[#, "c", "hbar"]; nonnegative[#, "mass"]; Append[#, "gap" -> #mass #c^2/#hbar]) &]

member[FieldScalar, "frequency", {"k"}, Sqrt[#c^2 #k^2 + #gap^2] &]
(* The group velocity, and 0 for a massless field at k = 0, where it has two. *)
member[FieldScalar, "velocity", {"k"}, With[{c = #c, gap = #gap}, over[If[TrueQ[c^2 #^2 + gap^2 == 0], 0, c^2 #/Sqrt[c^2 #^2 + gap^2]] &, #k]] &]

(* On a grid all is in machine numbers: the grid and its frequencies, and Sqrt[hbar/(2 w)] for each wave. A massless field has no such
   number at k = 0, and that wave is left out. *)
fieldGrid[p_, grid_] := (
  If[Not[MatchQ[grid, _GridPeriodic]], refuse["a field needs a periodic grid"]];
  known[p, "c", "hbar", "mass"];
  With[{w = N[Sqrt[p["c"]^2 grid["k"]^2 + p["gap"]^2]]}, {w, If[# > 0, Sqrt[N[p["hbar"]]/(2 #)], 0.] & /@ w}])
(* A massless field has no particles without a momentum. *)
fieldTurned[p_, psi_, grid_, w_, t_] := grid["to_k", psi] Exp[-I w N[t]] UnitStep[w - $MinMachineNumber]

(* phi and pi = d phi/dt a time t later, exactly: every wave turns at its own w. *)
member[FieldScalar, "evolve", {"phi", "pi", "grid", "t"}, Module[{p = #, g = #grid, t = N[#t], w, a, b},
  w = First[fieldGrid[p, g]]; {a, b} = {g["to_k", p["phi"]], g["to_k", p["pi"]]};
  <|"phi" -> Re[g["from_k", a Cos[w t] + b (If[# > 0, Sin[# t]/#, t] & /@ w)]], "pi" -> Re[g["from_k", b Cos[w t] - a w Sin[w t]]]|>] &]
member[FieldScalar, "energy", {"phi", "pi", "grid"}, Module[{p = #, g = #grid},
  fieldGrid[p, g]; g["to_k", p["pi"]];
  (p["pi"]^2 + p["c"]^2 abs2[g["from_k", I g["k"] g["to_k", p["phi"]]]] + p["gap"]^2 p["phi"]^2)/2] &]
(* The mean field of the coherent state whose particles all have the wavefunction psi. *)
member[FieldScalar, "ripple", {"psi", "grid", "t" -> 0}, Module[{g = #grid, w, root, u},
  {w, root} = fieldGrid[#, g]; u = root fieldTurned[#, #psi, g, w, #t];
  <|"phi" -> 2 Re[g["from_k", u]], "pi" -> 2 Im[g["from_k", w u]]|>] &]
(* One particle: its wavefunction, and the energy density above that of the vacuum. *)
member[FieldScalar, "particle", {"psi", "grid", "t" -> 0}, Module[{p = #, g = #grid, w, root, a},
  {w, root} = fieldGrid[p, g]; a = fieldTurned[p, p["psi"], g, w, p["t"]];
  <|"psi" -> g["from_k", a], "energy" -> Total[abs2[g["from_k", # root a]] & /@ {w, p["c"] g["k"], N[p["gap"]] + 0. w}]|>] &]
member[FieldScalar, "quanta", {"phi", "pi", "grid"}, Module[{g = #grid, w, root},
  {w, root} = fieldGrid[#, g];
  abs2[(w g["to_k", #phi] + I g["to_k", #pi]) root/N[#hbar]] g["dk"]] &]
member[FieldScalar, "correlation", {"grid"}, With[{g = #grid, root = Last[fieldGrid[#, #grid]]},
  Re[g["from_k", root^2 Exp[-I g["k"] First[g["x"]]]]]/Sqrt[2. Pi]] &]
member[FieldScalar, "zero_point", {"grid"}, N[#hbar] Total[First[fieldGrid[#, #grid]]]/2 &]
member[FieldScalar, "sample", {"normals", "grid"}, With[{g = #grid, root = Last[fieldGrid[#, #grid]]},
  Re[g["from_k", root g["to_k", #normals]]]/Sqrt[g["dx"]]] &]
