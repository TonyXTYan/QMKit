(* ::Package:: *)

(* Uniform grids, whose arrays are machine numbers, and transforms that carry their measure. *)

defineObject[GridPeriodic, {"n", "length", "center" -> 0},
  "a grid of n points, length/n apart, for transforms and split steps, with its momentum axis \"k\".",
  Module[{p = #, dx, dk},
    positive[p, "length"]; within[p, "n", 1, Infinity];
    dx = N[p["length"]/p["n"]]; dk = N[2 Pi/p["length"]];
    Join[p, <|"kind" -> "periodic", "length" -> N[p["length"]], "dx" -> dx, "dk" -> dk,
      "x" -> N[p["center"] - p["length"]/2] + dx Range[0, p["n"] - 1], "k" -> dk (Range[0, p["n"] - 1.] - Floor[p["n"]/2])|>]] &]

defineObject[GridDirichlet, {"n", "x_min", "x_max"},
  "a grid of n points between walls at x_min and x_max, where a wavefunction is zero.",
  Module[{p = #, dx},
    within[p, "n", 1, Infinity];
    If[Not[TrueQ[p["x_max"] > p["x_min"]]], refuse["the walls need x_min < x_max"]];
    dx = N[(p["x_max"] - p["x_min"])/(p["n"] + 1)];
    Join[p, <|"kind" -> "dirichlet", "dx" -> dx, "x" -> N[p["x_min"]] + dx Range[p["n"]]|>]] &]

both[{a_, b_}, _] := {a, b}
both[a_?(Not[ListQ[#]] &), _] := {a, a}
both[_, name_] := refuse[name, " must be a number or a pair"]

defineObject[Grid2DPeriodic, {"n", "length", "center" -> 0},
  "a periodic grid in x and y. Each setting is a pair, or one number for both axes. Arrays on it have x down and y across.",
  Module[{gx, gy},
    {gx, gy} = MapThread[GridPeriodic, {both[#n, "n"], both[#length, "length"], both[#center, "center"]}];
    <|"kind" -> "periodic", "shape" -> {gx["n"], gy["n"]}, "nx" -> gx["n"], "ny" -> gy["n"], "dx" -> gx["dx"], "dy" -> gy["dx"],
      "dA" -> gx["dx"] gy["dx"], "x" -> gx["x"], "y" -> gy["x"], "gx" -> gx, "gy" -> gy|>] &]

(* An array has to fit the grid: one value for each point. *)
fits[p_, f_] := With[{want = Lookup[p, "shape", {p["n"]}]},
  If[Dimensions[f] =!= want, refuse["expected an array of the dimensions ", want, ", got ", Dimensions[f]]]; f]
measure[p_] := Lookup[p, "dA", p["dx"]]

moments[axis_, density_, step_] := Module[{all = Total[density] step, mean},
  If[all == 0, refuse["zero density"]];
  mean = Total[axis density] step/all;
  <|"norm" -> Sqrt[all], "mean" -> mean, "sigma" -> Sqrt[Total[(axis - mean)^2 density] step/all]|>]

Scan[Function[grid,
  member[grid, "integrate", {"f"}, Total[fits[#, #f], Infinity] measure[#] &];
  member[grid, "norm", {"psi"}, Sqrt[Total[abs2[fits[#, #psi]], Infinity] measure[#]] &];
  member[grid, "normalize", {"psi"}, With[{size = #self["norm", #psi]}, If[size == 0, refuse["cannot normalise a zero wavefunction"]]; #psi/size] &];
  member[grid, "overlap", {"a", "b"}, Total[Conjugate[fits[#, #a]] fits[#, #b], Infinity] measure[#] &]],
  {GridPeriodic, GridDirichlet, Grid2DPeriodic}]

(* The interval from a to b sampled so that sums against it are integrals over it to third order in dx: hat-function weights are exact for
   linear integrands, and the second difference removes their next error, in dx^2. *)
ramp[u_] := With[{v = Clip[u]}, With[{up = UnitStep[v]}, (1 - up) (1 + v)^2/2 + up (1 - (1 - v)^2/2)]]
Scan[Function[grid,
  member[grid, "coverage", {"a", "b"}, Module[{p = #, hat},
    If[Not[TrueQ[p["b"] > p["a"]]], refuse["coverage needs a < b"]];
    hat[s_] := ramp[(p["b"] - p["x"])/p["dx"] - s] - ramp[(p["a"] - p["x"])/p["dx"] - s];
    N[(14 hat[0] - hat[-1] - hat[1])/12]] &];
  member[grid, "moments", {"psi"}, moments[#x, abs2[fits[#, #psi]], #dx] &]],
  {GridPeriodic, GridDirichlet}]

(* phi(k) = (dx/Sqrt[2 Pi]) Sum psi e^(-i k x), and back. *)
member[GridPeriodic, "to_k", {"psi"},
  RotateRight[Fourier[N[fits[#, #psi]], FourierParameters -> {1, -1}], Quotient[#n, 2]] Exp[-I #k First[#x]] #dx/Sqrt[2. Pi] &]
member[GridPeriodic, "from_k", {"phi"},
  InverseFourier[RotateLeft[fits[#, #phi] Exp[I #k First[#x]], Quotient[#n, 2]], FourierParameters -> {1, -1}] #n #dk/Sqrt[2. Pi] &]
member[GridPeriodic, "moments_k", {"phi"}, moments[#k, abs2[fits[#, #phi]], #dk] &]
Scan[member[GridDirichlet, #, {"f"}, refuse["transforms need a periodic grid"] &] &, {"to_k", "from_k", "moments_k"}]

member[Grid2DPeriodic, "product", {"fx", "fy"}, fits[#, KroneckerProduct[#fx, #fy]] &]
member[Grid2DPeriodic, "marginals", {"psi"},
  With[{density = abs2[fits[#, #psi]]}, <|"x" -> Total[density, {2}] #dy, "y" -> Total[density] #dx|>] &]
member[Grid2DPeriodic, "moments", {"psi"}, Module[{m = #self["marginals", #psi], x, y},
  x = moments[#x, m["x"], #dx]; y = moments[#y, m["y"], #dy];
  <|"norm" -> x["norm"], "mean_x" -> x["mean"], "sigma_x" -> x["sigma"], "mean_y" -> y["mean"], "sigma_y" -> y["sigma"]|>] &]
