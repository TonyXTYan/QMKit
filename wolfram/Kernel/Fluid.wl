(* ::Package:: *)

(* A flat quantum fluid: its energies by scale, its vortices, the flow of energy between scales, and a loop that acts on its sound. *)

coreWidth = 1/0.8249^2;       (* n = r^2/(r^2 + coreWidth xi^2) has the right slope in the middle of a vortex (Bradley and Anderson, PRX 2, 041001) *)
thinnest = 10^-3;             (* the least density, as a share of the usual one, that a smooth flow is worked out with *)

spectrumOf[f_] := Fourier[f, FourierParameters -> {1, -1}]
back[f_] := InverseFourier[f, FourierParameters -> {1, -1}]
softened[f_] := Re[back[f]]
middleOf[g_] := First[g["x"]] + g["length"]/2

define[FluidFlat, {"a", "omega", Splice[masses]},
  "what a gas with the scattering length a becomes that a trap with the angular frequency omega squeezes flat: <|\"thickness\", \"strength\", \"g\"|>.",
  (positive[#, "a", "omega", "m", "hbar"];
    With[{thickness = Sqrt[#hbar/(#m #omega)]}, With[{strength = Sqrt[8 Pi] #a/thickness}, <|"thickness" -> thickness, "strength" -> strength, "g" -> strength #hbar^2/#m|>]]) &]
define[FluidVortexPair, {"x1", "y1", "x2", "y2", "circulation", "t"},
  "two equal signed circulations in the open plane. Positive circulation turns anticlockwise.",
  wideProducts[Module[{p = #, dx, dy, distance, omega, half, s, c, x, y},
    If[!AllTrue[Values[p], NumericQ[#] && TrueQ[Im[#] == 0] &], refuse["a vortex pair needs six finite real numbers"]];
    dx = p["x1"] - p["x2"]; dy = p["y1"] - p["y2"]; distance = Sqrt[dx^2 + dy^2];
    If[!TrueQ[0 < distance < Infinity], refuse["the vortex separation must be finite and positive"]];
    omega = p["circulation"]/(Pi distance^2); half = omega p["t"]/2;
    s = Sin[half]; c = Cos[half];
    x = -s (s dx + c dy); y = s (c dx - s dy);
    <|"x1" -> p["x1"] + x, "y1" -> p["y1"] + y, "x2" -> p["x2"] - x, "y2" -> p["y2"] - y,
      "distance" -> distance, "omega" -> omega|>] &]]
define[FluidDampedMode, {"omega", "rate", "q", "p", "dt", "steps"},
  "one linear sound mode with q' = omega p and p' = -omega q - 2 rate p. Returns q, p and the energy loss summed at the midpoints.",
  Module[{s = #, q, p, turn, drag, a, twice, d, mid, loss = 0.},
    positive[s, "dt"]; nonnegative[s, "omega", "rate"]; within[s, "steps", 0, 1000000];
    known[s, "q", "p", "omega", "rate", "dt"];
    {q, p, turn, drag} = N[{s["q"], s["p"], s["omega"] s["dt"], s["rate"] s["dt"]}];
    a = turn/2; twice = 2 drag; d = 1 + drag + a a;
    If[!VectorQ[{q, p, d, twice}, MatchQ[#, _Real] &], refuse["a damped mode needs finite real values"]];
    Do[mid = (p - a q)/d; q += turn mid; p = 2 mid - p; loss += twice mid mid, {s["steps"]}];
    If[!VectorQ[{q, p, loss}, MatchQ[#, _Real] &], refuse["the mode or its loss is too large"]];
    <|"q" -> q, "p" -> p, "loss" -> loss|>] &]
define[FluidBox, {"grid", "side", "height", "edge" -> 1}, "the walls of a box with a flat bottom, side wide around the middle of the grid, that climb to height over about edge.",
  Module[{p = #, x, y}, positive[p, "side", "edge"];
    {x, y} = Abs[#["x"] - middleOf[#]] & /@ {p["grid"]["gx"], p["grid"]["gy"]};
    p["height"]/2 (1 + Tanh[N[(Outer[Max, x, y] - p["side"]/2)/p["edge"]]])] &]
define[FluidLikeness, {"vortices"}, "the share of vortices whose nearest neighbour turns the same way: 1/2 for signs drawn by lot, less for pairs and more for groups.",
  With[{all = #vortices}, If[Length[all] < 2, 1/2,
    Mean[MapIndexed[Function[{v, at}, With[{others = Delete[all, at]},
      Boole[First[MinimalBy[others, (#x - v["x"])^2 + (#y - v["y"])^2 &]]["sign"] == v["sign"]]]], all]]]] &]

define[FluidNextGap, {"short", "long", "prefer_long"},
  "the next observation interval and both remaining counts. A gap of zero ends the block.",
  Module[{a = #short, b = #long, prefer = #["prefer_long"], gap},
    If[!AllTrue[{a, b}, IntegerQ[#] && 0 <= # < 2^32 &], refuse["gap counts must be unsigned 32-bit integers"]];
    If[!MemberQ[{True, False}, prefer], refuse["prefer_long must be True or False"]];
    gap = Which[b > 0 && (prefer || a == 0), 2, a > 0, 1, True, 0];
    <|"gap" -> gap, "short" -> a - Boole[gap == 1], "long" -> b - Boole[gap == 2]|>] &]

vortexLinks[p_, nearest_] := Module[{a = p["before"], b = p["after"], reach = p["reach"], period = p["period"],
    left, right, choose, d, distance, square, scale, exact, limit, score, pair, links},
  If[!TrueQ[0 < reach < Infinity], refuse["reach must be finite and positive"]];
  If[period =!= None && !(Length[period] == 2 && VectorQ[period, TrueQ[2 reach < # < Infinity] &]), refuse["period needs two finite lengths above twice the reach"]];
  If[!AllTrue[Join[a, b], TrueQ[-Infinity < #x < Infinity && -Infinity < #y < Infinity && (#sign == 1 || #sign == -1)] &],
    refuse["each vortex needs finite coordinates and sign 1 or -1"]];
  (* Compare stored machine values exactly, including adjacent representable numbers. *)
  limit = If[MachineNumberQ[reach], SetPrecision[reach, Infinity], reach];
  (* Keep the minimum even when two candidates tie for it. *)
  choose[{count_, best_, old_}, cost_, edge_] := Which[
    cost < best, {count + 1, cost, edge}, cost > best, {count + 1, best, old}, True, {count + 1, best, None}];
  left = ConstantArray[{0, Infinity, None}, Length[a]]; right = ConstantArray[{0, Infinity, None}, Length[b]];
  Do[
    If[a[[i, "sign"]] != b[[j, "sign"]], Continue[]];
    d = Lookup[b[[j]], {"x", "y"}] - Lookup[a[[i]], {"x", "y"}];
    If[period =!= None, d = d - period Round[d/period]];
    If[AnyTrue[d, MachineNumberQ] || MachineNumberQ[reach],
      (* Select the scale before machine squaring. Undo it exactly on each comparison key. *)
      exact = SetPrecision[d, Infinity];
      scale = Which[Max[Abs[exact]] < 2^-511, 2^600, Max[Abs[exact]] >= 2^511, 2^-600, True, 1];
      square = Total[N[scale exact]^2];
      distance = SetPrecision[Sqrt[square], Infinity]/scale;
      square = SetPrecision[square, Infinity]/scale^2,
      square = Total[d^2]; distance = Sqrt[square]];
    If[distance <= limit,
      score = If[nearest, square, 0];
      pair = <|"i" -> i, "j" -> j, "dx" -> d[[1]], "dy" -> d[[2]]|>;
      left[[i]] = choose[left[[i]], score, pair];
      right[[j]] = choose[right[[j]], score, pair]],
    {i, Length[a]}, {j, Length[b]}];
  links = Select[Cases[Last /@ left, _Association], right[[#j, 3]] === # &];
  <|"links" -> links, "before" -> (First /@ left), "after" -> (First /@ right)|>]

define[FluidLink, {"before", "after", "reach", "period" -> None},
  "links between vortices of the same sign within reach when each is the other's only candidate. Give both lengths for a periodic grid.",
  vortexLinks[#, False] &]
define[FluidNearest, {"before", "after", "reach", "period" -> None},
  "links between vortices of the same sign within reach when each is the other's unique nearest candidate. Give both lengths for a periodic grid.",
  vortexLinks[#, True] &]

define[FluidWorldlines, {"phases", "shape", "periodic" -> False},
  "oriented vortex paths through face centres and the lower corners of ambiguous and masked cells, in grid steps from zero. Give a flat list of phases from -Pi to Pi or Indeterminate, with x changing fastest, then y, then time. Only the spatial axes wrap.",
  Module[{p = #phases, shape = #shape, periodic = #periodic, nx, ny, nt, faces, normals, centre, node, base, dx, dy, dt,
      phase, deltas, turns, a, b, next = <||>, incoming = <||>, issues, order, paths, path, k},
    If[!MemberQ[{True, False}, periodic], refuse["periodic must be True or False"]];
    If[!MatchQ[shape, {_Integer, _Integer, _Integer}] || Min[shape] < 2, refuse["shape needs three integer sample counts of at least two"]];
    {nx, ny, nt} = shape;
    If[periodic && Min[nx, ny] < 3, refuse["a periodic plane needs at least three samples per axis"]];
    If[!ListQ[p] || Length[p] != nx ny nt || !AllTrue[p, # === Indeterminate || (NumericQ[#] && TrueQ[-Pi <= # <= Pi]) &],
      refuse["give one phase from -Pi to Pi or Indeterminate per vertex in a flat list"]];
    (* Outward loops around the six faces. A shared centre is an exact key, including at a periodic seam. *)
    faces = {{1, 5, 7, 3}, {2, 4, 8, 6}, {1, 2, 6, 5}, {3, 7, 8, 4}, {1, 3, 4, 2}, {5, 6, 8, 7}};
    normals = {{-1, 0, 0}, {1, 0, 0}, {0, -1, 0}, {0, 1, 0}, {0, 0, -1}, {0, 0, 1}};
    node[origin_, i_] := With[{r = origin + (1 + normals[[i]])/2},
      If[periodic, centre[Mod[r[[1]], nx], Mod[r[[2]], ny], r[[3]]], centre @@ r]];
    dt = nx ny;
    issues = Reap[Do[
      base = 1 + x + nx (y + ny t);
      dx = If[x == nx - 1, 1 - nx, 1]; dy = If[y == ny - 1, nx (1 - ny), nx];
      phase = p[[base + {0, dx, dy, dx + dy, dt, dx + dt, dy + dt, dx + dy + dt}]];
      If[MemberQ[phase, Indeterminate], Sow[{x, y, t}, "masked"]; Continue[]];
      deltas = (RotateLeft[#] - # &) /@ (phase[[#]] & /@ faces);
      If[Min[Abs[Abs[Flatten[deltas]] - Pi]] <= 10^-12, Sow[{x, y, t}, "ambiguous"]; Continue[]];
      (* Raw increments sum to zero on a face. Only the wrapping corrections contribute. *)
      turns = -Total[Round[deltas/(2 Pi)], {2}];
      If[Total[Abs[turns]] > 2, Sow[{x, y, t}, "ambiguous"]; Continue[]];
      If[MemberQ[turns, 1],
        {a, b} = node[{x, y, t}, First[FirstPosition[turns, #]]] & /@ {-1, 1};
        AssociateTo[next, a -> b]; AssociateTo[incoming, b -> True]],
      {t, 0, nt - 2}, {y, 0, ny - If[periodic, 1, 2]}, {x, 0, nx - If[periodic, 1, 2]}], _, Rule][[2]];
    issues = Association @@ issues;
    (* Start at free ends first, then close each remaining loop in cell order. *)
    order = Keys[next];
    paths = Reap[Do[
      If[(!closed && KeyExistsQ[incoming, start]) || !KeyExistsQ[next, start], Continue[]];
      k = start;
      path = Reap[Sow[List @@ k];
        While[KeyExistsQ[next, k], b = next[k]; KeyDropFrom[next, k]; k = b; Sow[List @@ k]]][[2, 1]];
      Sow[path], {closed, {False, True}}, {start, order}]][[2]];
    <|"paths" -> Flatten[paths, 1], "ambiguous" -> Lookup[issues, "ambiguous", {}], "masked" -> Lookup[issues, "masked", {}]|>] &]

defineObject[FluidGas, {"grid", "g" -> 1, "density" -> 1, Splice[masses]},
  "a flat quantum fluid of the usual density, whose atoms push on each other with g |psi|^2: mu, healing, speed of sound and longest_step, and what it can be asked.",
  Module[{p = #, grid = #grid, mu, kx, ky, still, turn, dt},
    If[Head[grid] =!= Grid2DPeriodic, refuse["Fluid needs a Grid2DPeriodic"]];
    positive[p, "g", "density", "m", "hbar"];
    If[Not[AllTrue[grid["shape"], # >= 4 && IntegerQ[Log2[#]] &]], refuse["Fluid needs a power of two from 4 along each axis, got ", grid["shape"]]];
    mu = p["g"] p["density"];
    {kx, ky} = N[wavenumbers[grid[#]]] & /@ {"gx", "gy"};
    still[k_] := ReplacePart[k, Length[k]/2 + 1 -> 0.];                    (* a slope of the one wave that is its own opposite has no direction *)
    (* In a step the shortest wave turns by its kinetic energy, and by up to 2 ArcTan[mu dt/hbar] more by the push. Half a turn in all is too much. *)
    turn = N[p["hbar"] Pi^2 (1/grid["dx"]^2 + 1/grid["dy"]^2)/(2 p["m"])];
    Join[p, <|"mu" -> mu, "healing" -> p["hbar"]/Sqrt[p["m"] mu], "speed" -> Sqrt[mu/p["m"]],
      "longest_step" -> If[Not[NumericQ[turn] && NumericQ[mu]], Missing["Symbolic"], root[turn # + 2 ArcTan[N[mu/p["hbar"]] #] - Pi &, 0, Pi/turn]],
      "waves" -> mesh[kx, ky], "slopes" -> mesh[still[kx], still[ky]], "k2" -> Outer[Plus, kx^2, ky^2]|>]] &]

member[FluidGas, "frequency", {"k"}, With[{free = (#hbar #k)^2/(2 #m)}, Sqrt[free (free + 2 #mu)]/#hbar] &]
member[FluidGas, "bogoliubov", {"k"}, Module[{x, y, structure, scale},
  If[AnyTrue[If[ListQ[#k], #k, {#k}], Function[k, wrong[k, # > 0 &]]], refuse["bogoliubov needs wavenumbers above 0, got ", #k]];
  x = #k (#healing/2); y = Sqrt[1 + x^2]; structure = x/y; scale = 2 Sqrt[structure];
  (* Keep the small amplitude even for short waves where the structure factor rounds to 1. *)
  <|"u" -> (1 + structure)/scale, "v" -> 1/scale/(1 + structure)/y^2, "structure" -> structure|>] &]
member[FluidGas, "fastest_fading", {"k", "time"}, (positive[#, "time"]; With[{p = #}, over[Function[k, With[{w = p["self"]["frequency", k], time = p["time"]},
  Which[w == 0, 1/time, w time < Pi/2, Cos[w time] w^2 time/(4 Sin[w time/2]^2), True, 0]]], p["k"]]]) &]

fluidWave[p_, psi_] := N[fits[First[p["grid"]], psi]]
along2[p_, w_] := back[I # w] & /@ p["slopes"]                             (* the slopes along x and y of what has these waves *)

member[FluidGas, "energy", {"psi", "V" -> None}, Module[{p = #, psi, n, moving, rest},
  psi = fluidWave[p, p["psi"]]; n = abs2[psi];
  moving = p["hbar"]^2/(2 p["m"]) Total[p["k2"] abs2[spectrumOf[psi]], 2]/Length[Flatten[n]];
  rest = p["g"]/2 (n - p["density"])^2 + If[p["V"] === None, 0, fluidWave[p, p["V"]] n];
  N[moving + Total[rest, 2]] p["grid"]["dA"]] &]

(* Total mass and momentum, centre-of-mass velocity and kinetic energies, with no vector potential. *)
member[FluidGas, "motion", {"psi"}, Module[{p = #, weights, per, total, mass, first, momentum, velocity, bulk, spread, internal},
  weights = abs2[spectrumOf[fluidWave[p, p["psi"]]]];
  per = p["grid"]["dA"]/Length[Flatten[weights]]; total = Total[weights, 2];
  mass = p["m"] per total;
  If[Not[TrueQ[0 < mass < Infinity]], refuse["motion needs a finite positive total mass"]];
  first = Total[# weights, 2] & /@ p["slopes"];
  momentum = p["hbar"] per first; velocity = momentum/mass; bulk = momentum.velocity/2;
  (* Centre before squaring. A Nyquist wave has energy but no signed momentum. *)
  spread = Total[MapThread[(#2 - #3/total)^2 + (#1 - #2)^2 &, {p["waves"], p["slopes"], first}]];
  internal = p["hbar"]^2/(2 p["m"]) per Total[weights spread, 2];
  <|"mass" -> mass, "px" -> momentum[[1]], "py" -> momentum[[2]], "vx" -> velocity[[1]], "vy" -> velocity[[2]],
    "kinetic" -> bulk + internal, "bulk" -> bulk, "internal" -> internal|>] &]

(* sqrt(n) v and the slope of sqrt(n), each along x and y, and the squeezing. *)
fluidParts[p_] := Module[{psi = fluidWave[p, p["psi"]], size, parts},
  size = Abs[psi];
  parts = (Conjugate[psi] #/(size + 1 - Sign[size])) & /@ along2[p, spectrumOf[psi]];     (* 0 where psi is *)
  {Im[parts], Re[parts], (size^2 - p["density"]) If[p["inside"] === None, 1, fluidWave[p, p["inside"]]]}]

member[FluidGas, "spectra", {"psi", "inside" -> None}, Module[{p = #, g = #grid, flow, press, dense, along, k = #waves, k2 = #k2, dk, rings, ring, dx, dy, add, kin},
  {flow, press, dense} = fluidParts[p];
  flow = spectrumOf /@ flow; press = spectrumOf /@ press; dense = spectrumOf[dense];
  along = abs2[k[[1]] flow[[1]] + k[[2]] flow[[2]]]/(k2 + 1 - Sign[k2]);
  {dx, dy} = N[2 Pi/g[#]["length"]] & /@ {"gx", "gy"}; dk = Max[dx, dy];
  rings = Floor[Min[g["nx"] dx, g["ny"] dy]/(2 dk) + 10.^-9];
  ring = Flatten[Floor[Sqrt[k2]/dk + 1/2]];
  add[part_, weight_] := Lookup[GroupBy[Transpose[{ring, Flatten[part]}], First -> Last, Total], Range[0, rings], 0.] weight g["dA"]/Length[ring]/dk;
  kin = N[p["hbar"]^2/(2 p["m"])];
  <|"k" -> dk Range[0, rings], "vortical" -> add[Total[abs2[flow]] - along, kin], "sound" -> add[along, kin], "pressure" -> add[Total[abs2[press]], kin],
    "squeezed" -> add[abs2[dense], N[p["g"]/2]]|>] &]

(* The same parts at any k, for fields that have nothing beyond the grid. The integral over the directions of k is done by hand, which leaves the correlations of the fields weighed by
   Bessel functions of the distance (Bradley, Kumar, Pal and Yu, PRA 106, 043322). *)
member[FluidGas, "spectra_at", {"psi", "k", "inside" -> None}, Module[{p = #, g = #grid, ks = Flatten[{#k}], nx, ny, flow, press, dense, wide, pairs, x, y, r, twice, whole, turned, steep, squeezed, sum, kin},
  If[Not[VectorQ[ks, TrueQ[0 < # < Infinity] &]], refuse["spectra_at needs wavenumbers above 0, got ", p["k"]]];
  {nx, ny} = g["shape"]; {flow, press, dense} = fluidParts[p];
  wide[f_] := spectrumOf[PadRight[f, 2 {nx, ny}, 0.]];                                     (* on twice as many points each way no field meets its own images *)
  flow = wide /@ flow; press = wide /@ press; dense = wide[dense];
  twice = Outer[Times, ReplacePart[ConstantArray[2., nx], 1 -> 1.], ReplacePart[ConstantArray[2., ny], 1 -> 1.]]/2;
  pairs[waves_, way_ : 1] := With[{c = softened[waves][[All, ;; ny]]}, twice (c[[;; nx]] + way c[[Prepend[Range[2 nx, nx + 2, -1], 1]]])];
  {x, y} = mesh[N[g["dx"]] Range[0, nx - 1], N[g["dy"]] Range[0, ny - 1]]; r = Sqrt[x^2 + y^2];
  whole = pairs[Total[abs2[flow]]]; steep = pairs[Total[abs2[press]]]; squeezed = pairs[abs2[dense]];
  turned = ((x^2 - y^2) pairs[abs2[flow[[1]]] - abs2[flow[[2]]]] + 2 x y pairs[2 Re[Conjugate[flow[[1]]] flow[[2]]], -1])/(r^2 + 1 - Sign[r]);
  sum[n_, c_] := (# N[g["dA"]]^2/(2 Pi) Total[BesselJ[n, # r] c, 2]) & /@ N[ks];
  kin = N[p["hbar"]^2/(2 p["m"])];
  <|"k" -> ks, "vortical" -> kin (sum[0, whole] + sum[2, turned])/2, "sound" -> kin (sum[0, whole] - sum[2, turned])/2, "pressure" -> kin sum[0, steep],
    "squeezed" -> N[p["g"]/2] sum[0, squeezed]|>] &]

(* Of each square of four points its corners, once around, with the grid closed on itself. *)
corners[f_] := {f, RotateLeft[f, {1, 0}], RotateLeft[f, {1, 1}], RotateLeft[f, {0, 1}]}
member[FluidGas, "vortices", {"psi", "inside" -> None}, Module[{p = #, g = #grid, psi, four, turns, places, all},
  psi = fluidWave[p, p["psi"]]; four = corners[psi];
  turns = Total[(# - 2 Pi Boole[Positive[# - Pi]] + 2 Pi Boole[Negative[# + Pi]]) & /@ (RotateLeft[#] - #) &[N[corners[Arg[psi]]]], {1}];
  all = If[p["inside"] === None, 1, Times @@ corners[Map[Boole[TrueQ[# > 0]] &, fluidWave[p, p["inside"]], {2}]]];
  places = Position[UnitStep[Abs[turns] - 1.] all, 1 | 1., {2}];
  Function[at, Module[{a, b, c, d, level, east, north, det, u},
    {a, b, c, d} = Extract[#, at] & /@ four;
    level = (a + b + c + d)/4; east = (b + c - a - d)/2; north = (c + d - a - b)/2;             (* where the plane through the four corners is zero *)
    det = Re[east] Im[north] - Re[north] Im[east];
    u = If[det == 0, {0, 0}, {Re[north] Im[level] - Re[level] Im[north], Re[level] Im[east] - Re[east] Im[level]}/det];
    u = Clip[u, {-1/2, 1/2}] + 1/2;
    <|"x" -> g["x"][[at[[1]]]] + u[[1]] g["dx"], "y" -> g["y"][[at[[2]]]] + u[[2]] g["dy"], "sign" -> If[Extract[turns, at] > 0, 1, -1]|>]] /@ places] &]

(* The density and the flow of momentum, smoothed with e^(-k^2/2K^2). "held" is the energy of that smooth motion, and the other four add up to its rate of change: what comes
   "up" from smaller scales through the stresses that the smoothing hides, what the "pressure" does where the smooth flow spreads, and what the forces of V, "beams", and of a
   loop's potential, "loop", do. *)
member[FluidGas, "flux", {"psi", "scales", "V" -> None, "loop" -> None}, Module[{p = #, dA = #grid["dA"], k = #waves, psi, n, s, dens, flow, kin, stress, push, xx, xy, yy, force, beams, steer, each, names},
  names = {"held", "up", "pressure", "beams", "loop"};
  If[Not[VectorQ[p["scales"], TrueQ[# > 0] &]], refuse["scales must be positive wavenumbers, got ", p["scales"]]];
  psi = fluidWave[p, p["psi"]]; n = abs2[psi]; s = along2[p, spectrumOf[psi]]; dens = spectrumOf[n];
  flow = spectrumOf[p["hbar"] Im[Conjugate[psi] #]] & /@ s;
  kin = N[p["hbar"]^2/p["m"]]; push = N[p["g"]/2] spectrumOf[n^2];
  stress[a_, b_] := kin (spectrumOf[Re[Conjugate[s[[a]]] s[[b]]]] + k[[a]] k[[b]] dens/4);          (* what of the component a of momentum is carried along b *)
  {xx, xy, yy} = {stress[1, 1] + push, stress[1, 2], stress[2, 2] + push};
  force[None] = None; force[u_] := spectrumOf[-n Re[#]] & /@ along2[p, spectrumOf[fluidWave[p, u]]];
  {beams, steer} = force /@ {p["V"], p["loop"]};
  each = Function[scale, Module[{blur = Exp[-p["k2"]/(2. scale^2)], soft, mass, v, bend, Rxx, Rxy, Ryy, work},
    soft[f_] := softened[f blur];
    mass = p["m"] Clip[soft[dens], {thinnest p["density"], Infinity}];
    v = soft[#]/mass & /@ flow;
    bend = Re[along2[p, spectrumOf[#]]] & /@ v;                                 (* bend[[a, b]] is how the component a changes along b *)
    {Rxx, Rxy, Ryy} = {soft[xx] - mass v[[1]]^2, soft[xy] - mass v[[1]] v[[2]], soft[yy] - mass v[[2]]^2};
    work[None] = 0.; work[f_] := Total[v[[1]] soft[f[[1]]] + v[[2]] soft[f[[2]]], 2];
    dA {Total[mass (v[[1]]^2 + v[[2]]^2), 2]/2, Total[(Rxx - Ryy)/2 (bend[[1, 1]] - bend[[2, 2]]) + Rxy (bend[[1, 2]] + bend[[2, 1]]), 2],
      Total[(Rxx + Ryy)/2 (bend[[1, 1]] + bend[[2, 2]]), 2], work[beams], work[steer]}]] /@ p["scales"];
  AssociationThread[names, Transpose[each]]] &]

(* theta_1 of a square lattice at Pi (x + I y)/wide, but for a constant factor: zero at every place of the lattice, once around in phase. *)
latticeTheta[x_, y_, wide_] := Sum[With[{a = N[(2 j + 1) Pi/wide]}, (-1)^j Exp[-N[Pi] j (j + 1)] (KroneckerProduct[Sin[a x], Cosh[a y]] + I KroneckerProduct[Cos[a x], Sinh[a y]])], {j, 0, 7}]
member[FluidGas, "imprint", {"psi", "vortices", "side"}, Module[{p = #, side = #side, psi, cx, cy, x, y},
  positive[p, "side"];
  psi = fluidWave[p, p["psi"]];
  {cx, cy} = middleOf /@ {p["grid"]["gx"], p["grid"]["gy"]};
  {x, y} = N[Clip[#, {-side/2, side/2}]] & /@ {p["grid"]["x"] - cx, p["grid"]["y"] - cy};
  Scan[Function[v, Module[{at = {v["x"] - cx, v["y"] - cy}, sign = v["sign"], r2},
    If[Not[MemberQ[{1, -1}, sign]], refuse["the sign of a vortex is 1 or -1, got ", sign]];
    If[Not[TrueQ[Max[Abs[at]] < side/2]], refuse["a vortex must be inside the box, got ", v]];
    (* The flow between four walls is that of the vortex and its mirror images, and of theirs: a lattice twice as wide as the box. *)
    Scan[Function[image, With[{turn = Sign[latticeTheta[x - image[[1]], y - image[[2]], 2 side]]}, psi = psi If[image[[3]] > 0, turn, Conjugate[turn]]]],
      {{at[[1]], at[[2]], sign}, {-side - at[[1]], at[[2]], -sign}, {at[[1]], -side - at[[2]], -sign}, {-side - at[[1]], -side - at[[2]], sign}}];
    r2 = Outer[Plus, (x - at[[1]])^2, (y - at[[2]])^2];
    psi = psi Sqrt[r2/(r2 + coreWidth p["healing"]^2)]]], p["vortices"]];
  psi] &]

(* Steps of about 0.2 hbar/mu in imaginary time. *)
member[FluidGas, "settle", {"psi", "V", "time"}, Module[{p = #, psi, u, steps, tau, fade, press},
  positive[p, "time"]; known[p, "time"];
  psi = fluidWave[p, p["psi"]]; u = fluidWave[p, p["V"]];
  steps = Max[Floor[N[p["time"] p["mu"]/(p["hbar"]/5)] + 1/2], 1];
  tau = N[p["time"]/steps/p["hbar"]];
  fade = Exp[-tau N[p["hbar"]^2/(2 p["m"])] p["k2"]];
  press[f_] := f Exp[-tau/2 (u + p["g"] abs2[f] - p["mu"])];
  Do[psi = press[back[spectrumOf[press[psi]] fade]], {steps}];
  psi] &]

(* A loop looks at the density every so often and answers with a potential that has, for each wave, 2 m rate/(density k^2) times how fast that wave changes. Nothing can be changed in
   place here, so a look gives the potential and the loop to go on with. No rate is more than half the fastest fading. *)
member[FluidGas, "loop", {"rate", "time", "most" -> Infinity, "delay" -> 0}, Module[{p = #, limit, asked, k},
  positive[p, "time"]; whole[p, 0, "delay"];
  If[Not[TrueQ[p["most"] > 0]], refuse["most must be positive, got ", p["most"]]];
  k = Rest[Flatten[Sqrt[p["k2"]]]];
  asked = If[NumericQ[p["rate"]], ConstantArray[N[p["rate"]], Length[k]], N[p["rate"] /@ k]];
  If[Not[VectorQ[asked, NumericQ]], refuse["rate must be finite for every k above 0"]];
  limit = N[p["self"]["fastest_fading", k, p["time"]]]/2;
  FluidLoop[<|"time" -> p["time"], "most" -> p["most"], "delay" -> p["delay"], "last" -> None, "waiting" -> {},
    "gain" -> ArrayReshape[Prepend[2 p["m"] MapThread[Clip[#1, {-#2, #2}] &, {asked, limit}]/(p["density"] k^2), 0.], Dimensions[p["k2"]]]|>]] &]
FluidLoop::usage = "FluidLoop is what FluidGas[...][\"loop\", rate, time] gives: {potential, loop} = loop[\"look\", density].";
FluidLoop[data_Association][name_String, given___] := guard[ask[FluidLoop, data, name, {given}]]
member[FluidLoop, "look", {"density"}, Module[{p = #, now, push, waiting},
  now = N[fits[<|"shape" -> Dimensions[p["gain"]]|>, p["density"]]];
  push = If[p["last"] === None, 0. now, With[{v = softened[spectrumOf[(now - p["last"])/N[p["time"]]] p["gain"]]}, If[p["most"] === Infinity, v, Clip[v, {-1, 1} p["most"]]]]];
  waiting = Append[p["waiting"], push];
  {If[Length[waiting] > p["delay"], First[waiting], 0. now],
    FluidLoop[<|KeyDrop[p, {"self", "density"}], "last" -> now, "waiting" -> If[Length[waiting] > p["delay"], Rest[waiting], waiting]|>]}] &]
