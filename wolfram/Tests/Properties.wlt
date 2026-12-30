(* What has to hold for any input: equations solved symbolically, simulations against closed forms, conservation, and refusals. *)

Needs["QMKit`"];

near[a_, b_, by_] := Max[Abs[Flatten[{N[a - b]}]]] < by
(* A call that is refused says so and gives a Failure. *)
refused[call_] := Quiet[MatchQ[call, _Failure]]
SetAttributes[refused, HoldAll];
packet2D[g_, x_, y_, t_: 0, m_: 1, hbar_: 1] := g["product", PacketsFreeGaussian[Sequence @@ x, m, hbar]["psi", g["x"], t], PacketsFreeGaussian[Sequence @@ y, m, hbar]["psi", g["y"], t]]
(* H psi - E psi, and i hbar d psi/dt - H psi *)
stationary[psi_, V_, energy_, m_, hbar_] := -hbar^2/(2 m) D[psi, x, x] + (V - energy) psi

(* -- formulas -- *)

VerificationTest[{WellsInfinite[L, m, h]["energy", n], WellsInfinite[1]["energy", 1], ScatterBarrier[6, 1/2]["T", 6], Hydrogen[]["energy", 2]},
  {h^2 n^2 Pi^2/(2 L^2 m), Pi^2/2, 4/7, -1/8}, TestID -> "exact input gives exact results"]
VerificationTest[Simplify[stationary[WellsInfinite[L, m, h]["psi", 3, x], 0, WellsInfinite[L, m, h]["energy", 3], m, h], 0 < x < L], 0,
  TestID -> "the infinite well solves its equation"]
VerificationTest[Table[Simplify[stationary[WellsHarmonic[w, m, h]["psi", n, x], m w^2 x^2/2, WellsHarmonic[w, m, h]["energy", n], m, h], {w > 0, m > 0, h > 0}], {n, 0, 4}],
  {0, 0, 0, 0, 0}, TestID -> "the oscillator solves its equation"]
VerificationTest[With[{psi = PacketsFreeGaussian[s, x0, k0, m, h]["psi", x, t]}, Simplify[(I h D[psi, t] + h^2/(2 m) D[psi, x, x])/psi]], 0,
  TestID -> "the free packet solves its equation"]
VerificationTest[Integrate[WellsInfinite[2]["psi", 1, x] x WellsInfinite[2]["psi", 2, x], {x, 0, 2}] - WellsInfinite[2]["x_matrix", 1, 2] // Simplify, 0,
  TestID -> "a matrix element is its integral"]
VerificationTest[Hydrogen[]["position_matrix", {2, 1, 0}, {1, 0, 0}], {0, 0, 128 Sqrt[2]/243}, TestID -> "hydrogen's 1s-2p element"]
VerificationTest[Table[With[{psi = Hydrogen[Z]["radial", s[[1]], s[[2]], r]},
    Simplify[-D[r psi, r, r]/(2 r) + (s[[2]] (s[[2]] + 1)/(2 r^2) - Z/r - Hydrogen[Z]["energy", s[[1]]]) psi]], {s, {{1, 0}, {3, 1}, {4, 2}}}],
  {0, 0, 0}, TestID -> "hydrogen solves its equation"]
VerificationTest[Table[Integrate[Hydrogen[]["radial", n, 1, r] Hydrogen[]["radial", 3, 1, r] r^2, {r, 0, Infinity}], {n, 2, 4}], {0, 1, 0},
  TestID -> "hydrogen's states are orthonormal"]
VerificationTest[Hydrogen[2]["r_matrix", 5, 2, 5, 2] - Hydrogen[2]["mean_r", 5, 2], 0, TestID -> "a mean radius is a matrix element"]
VerificationTest[N[WellsFinite[10`40, 1]["energy", 3], 30], WellsFinite[10`60, 1]["energy", 3], SameTest -> (Abs[#1 - #2] < 10^-28 &),
  TestID -> "more digits where there are more to start from"]
VerificationTest[{GroverSearch[4]["success", 1], BellChsh[BellCorrelation @@@ {{0, Pi/4}, {0, 3 Pi/4}, {Pi/2, Pi/4}, {Pi/2, 3 Pi/4}}], CondensatePolylog[2, 1], HomClassical[1]},
  {1, 2 Sqrt[2], Pi^2/6, 1/2}, TestID -> "exact values elsewhere"]
VerificationTest[Superpose[WellsInfinite[1], {1, Sqrt[2]}]["mean_energy"], 3 Pi^2/2, SameTest -> (Simplify[#1 - #2] === 0 &), TestID -> "a superposition's mean energy"]
VerificationTest[{WellsInfinite[1, "hbar" -> 2]["energy", 1], WellsInfinite["L" -> 1, "hbar" -> 2]["energy", 1]}, {2 Pi^2, 2 Pi^2}, TestID -> "settings by name"]

(* -- grids, wells and scattering -- *)

VerificationTest[Table[Module[{g = GridPeriodic[n, 10, 1], psi, phi}, SeedRandom[n]; psi = RandomComplex[1 + I, n]; phi = g["to_k", psi];
    near[g["from_k", phi], psi, 10^-13] && near[Total[Abs[phi]^2] g["dk"], g["norm", psi]^2, 10^-12] && g["k"][[Quotient[n, 2] + 1]] == 0], {n, {8, 101, 300}}],
  {True, True, True}, TestID -> "transforms keep the norm and undo each other"]
VerificationTest[Table[With[{g = GridPeriodic[n, 40, 7/10], p = PacketsFreeGaussian[1.3, 0.9, 1.5]}, near[g["to_k", p["psi", g["x"]]], p["phi", g["k"]], 10^-12]], {n, {255, 256}}],
  {True, True}, TestID -> "the transform of a packet is the closed form"]
VerificationTest[Module[{g = Grid2DPeriodic[{128, 64}, {30, 24}], fx = PacketsFreeGaussian[1.3, 0.9, 0.8], fy = PacketsFreeGaussian[1.1, -0.4, -0.6], a, b, psi},
    {a, b} = Sqrt[2. Pi] {fx["phi", 0.5], fy["phi", 0.5]}; psi = fx["psi", g["x"]] Exp[-0.5 I g["x"]];
    {Abs[Im[a]] > 0.2 && near[g["gx"]["integrate", psi], a, 10^-12], near[g["integrate", g["product", psi, fy["psi", g["y"]] Exp[-0.5 I g["y"]]]], a b, 10^-12],
      near[g["gx"]["overlap", psi, 2 I psi], 2 I, 10^-12], refused[g["gx"]["integrate", Rest[psi]]]}],
  {True, True, True, True}, TestID -> "the integral of a complex function is a transform"]
VerificationTest[Module[{miss = Table[With[{g = GridPeriodic[n, 16]}, Max[Table[
      Abs[g["integrate", g["coverage", a, a + 3.47] Cos[1.3 g["x"]]] - (Sin[1.3 (a + 3.47)] - Sin[1.3 a])/1.3], {a, -1.5, -1.2, 0.013}]]], {n, {64, 128, 256}}]},
    Min[Most[miss]/Rest[miss]] > 6], True, TestID -> "coverage is of third order"]
VerificationTest[Module[{g = Grid2DPeriodic[{64, 128}, {24, 30}, {0.5, 0}], psi},
    psi = packet2D[g, {1.2, -4, 2}, {1.5, 1, -1}];
    Dimensions[psi] === g["shape"] && near[Values[g["moments", psi]], {1, -4, 1.2, 1, 1.5}, 10^-7] && near[g["overlap", psi, 2 I psi], 2 I, 10^-7]], True,
  TestID -> "a grid in two dimensions"]
VerificationTest[Table[Module[{w = WellsFinite @@ s, a = s[[2]]}, w["count"] == Ceiling[2 w["gamma0"]/Pi] && AllTrue[w["bound_states"], With[{l = #l, k = #kappa},
      Abs[If[#parity === "even", l Sin[l a] - k Cos[l a], l Cos[l a] + k Sin[l a]]] < 10^-9 (l + k + 1)] &]], {s, {{0.05, 0.1}, {10., 1}, {200., 5, 3, 0.5}, {37., 2.2, 0.7, 1.9}}}],
  {True, True, True, True}, TestID -> "finite wells"]
VerificationTest[Table[Module[{s = ScatterPiecewise[{0, c[[2]]}, {0, c[[1]], 0}]["solve", c[[3]]], w = ScatterPiecewise[{-c[[2]], c[[2]]}, {0, -c[[1]], 0}]["solve", c[[3]]]},
    Abs[s["T"]/ScatterBarrier[c[[1]], c[[2]]]["T", c[[3]]] - 1] < 10^-9 && near[s["T"] + s["R"], 1, 10^-9] && near[w["T"], ScatterWell[c[[1]], c[[2]]]["T", c[[3]]], 10^-9]
      && near[ScatterPiecewise[{0}, {0, c[[1]]}]["solve", c[[3]]]["T"], ScatterStep[c[[1]]]["T", c[[3]]], 10^-12]],
    {c, {{0.1, 3, 0.01}, {6, 0.5, 4.5}, {6, 0.5, 6.}, {20, 3, 5.}, {4, 1.3, 39.}}}], {True, True, True, True, True}, TestID -> "scattering two ways"]
VerificationTest[Module[{e = {-1, 0, 0.7}, V = {0, -2, 3, 0.5}, s, h = 10.^-4}, s = ScatterPiecewise[e, V]["solve", 1.4];
    near[s["psi", e - 10.^-9], s["psi", e + 10.^-9], 10^-7] && AllTrue[Transpose[{{-3., -0.5, 0.35, 2.}, V}],
      Abs[-{1, -2, 1} . s["psi", #[[1]] + {h, 0, -h}]/(2 h^2) + (#[[2]] - 1.4) s["psi", #[[1]]]] < 10^-5 &]], True, TestID -> "a scattering state solves its equation"]
VerificationTest[Module[{w = WellsInfinite[1], miss}, miss = Table[With[{d = GridDirichlet[n, 0, 1]}, Abs[Solve1DEigen[ConstantArray[0, n], d, "count" -> 3]["energies"][[3]] - N[w["energy", 3]]]], {n, {99, 199, 399}}];
    Max[Abs[Most[miss]/Rest[miss] - 4]] < 0.2], True, TestID -> "eigenstates converge as dx^2"]
VerificationTest[Module[{d = GridDirichlet[1500, -10, 10], found, ho = WellsHarmonic[1.]}, found = Solve1DEigen[d["x"]^2/2, d, "count" -> 4];
    near[found["energies"], {0.5, 1.5, 2.5, 3.5}, 2 10^-4] && And @@ Table[near[found["states"][[n + 1]], (-1)^n ho["psi", n, d["x"]], 10^-3], {n, 0, 3}]], True, TestID -> "the oscillator on a grid"]
VerificationTest[Module[{step = 2/45., g, region, found, off, zero = {2.404825557695773, 3.831705970207512, 3.831705970207512, 5.135622301840683}},
    g = Grid2DPeriodic[70, 70 step, {0.31 step, 0.17 step}]; region = Outer[1 - Sqrt[#1^2 + #2^2] &, g["x"], g["y"]];
    found = Solve2DEigen[ConstantArray[0, {70, 70}], g, region, "count" -> 4]; off = Abs[found["energies"]/(zero^2/2) - 1];
    {Max[off] < 0.004, First[off] < 0.0015, near[g["norm", #] & /@ found["states"], 1, 10^-12], Max[Abs[(1 - UnitStep[region]) #] & /@ found["states"]] == 0}],
  {True, True, True, True}, TestID -> "eigenstates between round walls"]
VerificationTest[Module[{h = 3./30, levels = 1 - Cos[N[Pi] Range[29]/30]}, near[
    Solve2DEigen[ConstantArray[0, {30, 30}], Grid2DPeriodic[30, 3], "count" -> 20]["energies"] h^2, Take[Sort[Flatten[Outer[Plus, levels, levels]]], 20], 10^-11]],
  True, TestID -> "every one of a square's pairs of levels"]
VerificationTest[Module[{d = GridDirichlet[400, 0, 1], miss}, miss[e_] := Solve1DShoot[ConstantArray[0, 400], d, e]["mismatch"];
    Append[Table[miss[0.99 n^2 Pi^2/2] miss[1.01 n^2 Pi^2/2] < 0, {n, 3}], Abs[miss[2 Pi^2]] < 10^-6]], {True, True, True, True}, TestID -> "shooting"]
VerificationTest[Module[{w = WellsInfinite[2, 1.5, 0.8], s, xs = Range[0., 2, 0.05], back, map}, back = 2 Pi 0.8/w["energy", 1];
    s = Superpose[w, {0.3, 0, I, -0.5, 0.2 + 0.1 I, 0.7}]; map = s["psi_map", xs, {0, 0.137, back/2, back}];
    near[map[[2]], s["psi", xs, 0.137], 10^-12] && near[map[[4]], map[[1]], 10^-11] && near[map[[3]], -Reverse[map[[1]]], 10^-11]], True, TestID -> "revivals"]

(* -- evolution -- *)

VerificationTest[Module[{g = GridPeriodic[1024, 80], p = PacketsFreeGaussian[1., -10, 2]},
    near[Evolve1DSplitStep[g, ConstantArray[0, 1024], 0.01]["step", p["psi", g["x"]], 300], p["psi", g["x"], 3], 10^-10]], True, TestID -> "a free packet, step by step"]
VerificationTest[Module[{g = GridPeriodic[512, 40], V, start, run, there, exact}, V = 0.15 g["x"]^2; start = PacketsFreeGaussian[1., 3]["psi", g["x"]];
    run[dt_, steps_, psi_: start] := Evolve1DSplitStep[g, V, dt]["step", psi, steps];
    there = run[0.01, 200]; exact = run[0.0005, 4000];
    {near[g["norm", there], 1, 10^-12], near[run[-0.01, 200, there], start, 10^-11], 3.5 < Max[Abs[run[0.02, 100] - exact]]/Max[Abs[there - exact]] < 4.5}],
  {True, True, True}, TestID -> "norm, reversal and second order"]
VerificationTest[Module[{g = GridPeriodic[512, 80], psi}, (* the README's example *)
    psi = Evolve1DSplitStep[g, 6 g["coverage", 0, 0.5], 0.005]["step", PacketsFreeGaussian[1, -15, 3]["psi", g["x"]], 2000];
    Round[g["integrate", Abs[psi]^2 UnitStep[g["x"] - 0.5 - 10^-9]], 0.0001]], 0.4409, SameTest -> Equal, TestID -> "a packet meets a barrier"]
VerificationTest[Module[{g = GridPeriodic[4, 4], V = ConstantArray[0, 4], stepper, bad},
    stepper = Evolve1DSplitStep[g, V, 0.01, "mask" -> ConstantArray[0.5, 4]];
    bad = {Range[3], Range[5], {Range[4]}, List /@ Range[4]};
    And @@ Flatten[Table[{refused[Evolve1DSplitStep[g, a, 0.01]], refused[Evolve1DSplitStep[g, V, 0.01, "mask" -> a]],
      refused[stepper["step", a]]}, {a, bad}]] && near[stepper["step", ConstantArray[1 + I, 4], 2], ConstantArray[0.25 + 0.25 I, 4], 10^-12]],
  True, TestID -> "one-dimensional fields and waves fit the grid"]
VerificationTest[Module[{g = Grid2DPeriodic[{128, 256}, {56, 64}], x = {1.2, -4, 2}, y = {1.5, 1, -1}},
    near[Evolve2DSplitStep[g, ConstantArray[0, {128, 256}], 0.02, 0.7, 1.3]["step", packet2D[g, x, y, 0, 0.7, 1.3], 50], packet2D[g, x, y, 1, 0.7, 1.3], 10^-9]], True, TestID -> "a free packet in two dimensions"]
VerificationTest[Module[{g = Grid2DPeriodic[64, 24], s, psi, lost}, s = Evolve2DSplitStep[g, ConstantArray[0, {64, 64}], 0.02, "mask" -> Evolve2DAbsorbingMask[g, {6, 4}]];
    {psi, lost} = s["step", g["normalize", packet2D[g, {1.2, 0, 3}, {1.5, 0, 1}]], 250, ConstantArray[0, {64, 64}]];
    g["norm", psi]^2 < 0.2 && near[g["norm", psi]^2 + g["integrate", lost], 1, 10^-12]], True, TestID -> "what the mask takes is counted"]
VerificationTest[Module[{g = Grid2DPeriodic[{128, 64}, {30, 24}], kx = 2. Pi/30, ky = 2. Pi/24, X, Y, chi, A, start, zero = ConstantArray[0., {128, 64}]},
    {X, Y} = {Transpose[ConstantArray[g["x"], 64]], ConstantArray[g["y"], 128]};
    chi = 1.5 Sin[kx X] Cos[ky Y] + kx X; A = 1.3 {1.5 kx Cos[kx X] Cos[ky Y] + kx, -1.5 ky Sin[kx X] Sin[ky Y]};
    start = packet2D[g, {1.2, -2, 1.5}, {1.5, 0.5, -1}, 0, 0.8, 1.3];
    near[Evolve2DSplitStep[g, zero, 0.02, 0.8, 1.3, "A" -> A]["step", Exp[I chi] start, 60], Exp[I chi] Evolve2DSplitStep[g, zero, 0.02, 0.8, 1.3]["step", start, 60], 2 10^-5]],
  True, TestID -> "a pure gauge changes only the phase"]
VerificationTest[Module[{g = Grid2DPeriodic[128, 32], X, Y, A, start, psi, at, w = 1.5/1.2, zero = ConstantArray[0., {128, 128}]},
    {X, Y} = {Transpose[ConstantArray[g["x"], 128]], ConstantArray[g["y"], 128]}; A = 0.75 {-Y, X};
    start = packet2D[g, {0.8, 0, 2.4}, {0.8, 0, 0}, 0, 1.2];
    psi = Evolve2DSplitStep[g, zero, 0.01, 1.2, "A" -> A]["step", start, 200]; at = g["moments", psi];
    {near[at["mean_x"], 2/w Sin[2 w], 10^-4], near[at["mean_y"], -2/w (1 - Cos[2 w]), 10^-4], near[Evolve2DSplitStep[g, zero, -0.01, 1.2, "A" -> A]["step", psi, 200], start, 10^-11]}],
  {True, True, True}, TestID -> "round a circle in a field, and back"]
VerificationTest[Module[{g = Grid2DPeriodic[16, 8], A, i = 14, j = 3}, A = Evolve2DFluxTube[g, 0.3, 0.5, {1, -0.5}, 1.1];
    near[A[[All, i, j]], 0.33 {-(g["y"][[j]] + 0.5), g["x"][[i]] - 1}/((g["x"][[i]] - 1)^2 + (g["y"][[j]] + 0.5)^2), 10^-12]], True, TestID -> "a flux tube"]

(* -- the rest -- *)

VerificationTest[Module[{g = GridPeriodic[256, 24], ps = Range[-6., 6, 0.2], c = PhaseSpaceCat[1.5 - 0.6 I, 0.8, 0, 1.3, 0.7, 1.1], b, xi, psi, W},
    b = Sqrt[2] c["amplitude"]; xi = g["x"]/c["x0"];
    psi = Exp[-(xi - Re[b])^2/2 + I Im[b] xi] + Exp[0.8 I - (xi + Re[b])^2/2 - I Im[b] xi];
    W = PhaseSpaceWigner[g["normalize", psi], g, ps, 1.1];
    near[W, c["wigner", g["x"], ps], 10^-10]], True, TestID -> "a cat's Wigner function two ways"]
VerificationTest[Module[{c = PhaseSpaceCat[2, 0, 0.1], xs = Range[-9., 9, 0.1], W}, Table[W = c["wigner", xs, xs, t];
    near[Total[W, 2] 0.01, 1, 10^-9] && near[Total[W, {2}] 0.1, c["density", xs, t], 10^-9] && near[2 Pi Total[W^2, 2] 0.01, c["purity", t], 10^-9], {t, {0, 1, 30}}]],
  {True, True, True}, TestID -> "a cat losing energy"]
VerificationTest[Table[With[{r = SpinRotation[j, 0.7]}, near[r . SpinRotation[j, -1.1], SpinRotation[j, -0.4], 10^-11] && near[Total[SpinKernel[N[j]]], 1, 10^-11]], {j, {1/2, 3, 40}}],
  {True, True, True}, TestID -> "spins turn"]
VerificationTest[{near[SpinRotation[5/2, 7/10], SpinRotation[2.5, 0.7], 10^-13], near[SpinKernel[5/2], SpinKernel[2.5], 10^-12], SpinKernel[1/2]}, {True, True, {(1 + Sqrt[3])/2, (1 - Sqrt[3])/2}},
  SameTest -> (Simplify[#1[[3]] - #2[[3]]] === {0, 0} && Most[#1] === Most[#2] &), TestID -> "the exact spins are the numerical ones"]
VerificationTest[Table[Module[{psi = N[SpinTwisted[n, 0.02]], m = n/2 - Range[0, n], raise, t = SpinTwist[n, 0.02]}, raise = Sqrt[n/2 (n/2 + 1) - Rest[m] (Rest[m] + 1)];
    near[Total[Abs[psi]^2], 1, 10^-12] && near[Re[Total[Conjugate[Most[psi]] raise Rest[psi]]], n/2 t["mean"], 10^-9]], {n, {2, 7, 200}}], {True, True, True}, TestID -> "twisted spins"]
VerificationTest[{SpinKernel[3, 1], SpinKernel[5/2, -1], near[SpinKernel[20., 1], Table[(-1)^i Binomial[41, i + 1], {i, 0, 40}], 1], near[N[SpinKernel[5/2, 1/2]], SpinKernel[2.5, 0.5], 10^-12]},
  {{7, -21, 35, -35, 21, -7, 1}, {1, 0, 0, 0, 0, 0}, True, True}, TestID -> "pictures of a spin from Husimi to P"]
VerificationTest[With[{start = N[SpinTwisted[40, 0]], want = SpinTwist[40, 0.1]}, {
    near[SpinEvolve[start, 0.1, {0, 0, 0}, {{0, 0, 0}, {0, 0, 0}, {0, 0, 1}}], SpinTwisted[40, 0.1], 10^-11],
    near[Lookup[SpinSqueezing[SpinTwisted[40, 0.1]], Keys[want]], Values[want], 10^-9],
    SpinSqueezing[SpinEvolve[start, 0.04, {0, 0, 0}, {{0, 0, 0}, {0, 0, 1}, {0, 1, 0}}]]["wineland"] < 0.1,
    SpinSqueezing[{1, 0, 1}/Sqrt[2]]["fisher"], SpinMoments[{0, 0, 1, 0, 0}]["spread"], SpinEvolve[{1, 0}, t, {w, 0, 0}]}],
  {True, True, True, 2, {{3, 0, 0}, {0, 3, 0}, {0, 0, 0}}, {Cos[t w/2], -I Sin[t w/2]}}, TestID -> "any field and any twist"]
VerificationTest[Module[{l = LatticeOptical[12., 1.3, 0.8, 1.1], er, q}, er = N[l["recoil"]]; q = 12/(4 er);
    Table[near[l["energy", k], er MathieuCharacteristicA[k 1.3/Pi, q] + 6, 10^-9], {k, {0.3, 1.1, 2.2}}]], {True, True, True}, TestID -> "bands are Mathieu's"]
VerificationTest[Module[{l = LatticeOptical[N[Pi^2]], g = GridPeriodic[1024, 64], force, psi}, force = 0.3 l["gap"]^2/4; psi = l["packet", g, "sigma" -> 3];
    {near[l["populations", psi, g][[1]], 1, 10^-12], near[1 - l["populations", Evolve1DSplitStep[g, l["potential", g["x"]] - force g["x"], l["bloch_period", force]/1500]["step", psi, 1500], g, 1][[1]],
      l["zener", force], 0.004]}], {True, True}, TestID -> "Bloch oscillation and Zener tunnelling"]
VerificationTest[Module[{s = GroverSearch[256, 3], psi = ConstantArray[1/16, 256], places = {4, 78, 201}, v},
    And @@ Table[v = s["amplitudes", N[k]]; psi[[places]] *= -1; psi = 2 Mean[psi] - psi; near[s["amplitudes", k + 1.]["marked"], psi[[4]], 10^-12] && near[s["amplitudes", k + 1.]["rest"], psi[[1]], 10^-12],
      {k, 0, s["best"] + 2}]], True, TestID -> "Grover's register"]
VerificationTest[Module[{r = ShorRegister[12, 9], comb = ConstantArray[0., 512]}, comb[[6 ;; ;; 12]] = 1/Sqrt[N[r["teeth", 5]]];
    near[Fourier[comb], Table[r["amplitude", c, 5], {c, 0, 511}], 10^-12] && near[Total[r["probabilities"]], 1, 10^-12]], True, TestID -> "Shor's register"]
VerificationTest[{ShorOrder[7, 15], ShorQubits[15], ShorFactors[7, 4, 15], ShorPeriod[192, 8, 7, 15], ShorConvergents[427, 11, 21], ShorFactors[7, 3, 15]},
  {4, 8, {3, 5}, 4, {{0, 1}, {1, 4}, {1, 5}, {4, 19}}, {}}, TestID -> "Shor's arithmetic"]
VerificationTest[Module[{d = IonsDesign[2/5, 2], g}, g = IonsGate[2/5, d["detuning"], 3]; {Simplify[g["fidelity", d["time"]]], Simplify[Total[g["populations", t]]]}], {1, 1}, TestID -> "a gate on two ions"]
VerificationTest[Module[{v = {9/25, 12/25, 4/5}, arrows}, arrows = TeleportArrows[v]; {Table[TeleportFix[arrows[[i + 1]], i] === v, {i, 0, 3}], Total[arrows]}], {{True, True, True, True}, {0, 0, 0}},
  TestID -> "teleportation"]
VerificationTest[{Simplify[TeleportRegister[TeleportRegister[{a, b, c, d}, {3, 1}], {3, 1}]], Total[Abs[TeleportRegister[{1, 2, 3, 4}, #]]^2 & /@ Tuples[Range[0, 3], 2]], Total[TeleportSwap[1/2, 1/3]], TeleportIntact[1/3, 2]},
  {{a, b, c, d}, {120, 120, 120, 120}, {0, 0, 0}, 1/4}, TestID -> "teleporting a register, and swapping"]
VerificationTest[Module[{psi, jump = FramesChange}, SeedRandom[1]; psi = RandomComplex[1 + I, {32, 32}]; {jump[jump[jump[psi]]] === psi, near[FramesPurity[KroneckerProduct[psi[[1]], psi[[2]]]], 1, 10^-12]}],
  {True, True}, TestID -> "from frame to frame"]
VerificationTest[Module[{k = PathsKinked[0.8, 1.7, 1.2, 0.4], a = 0.3, b = -0.9, ys = Range[-1., 1.4, 0.0001]},
    {near[k["opening", a, b, -Infinity, Infinity], k["whole"]["kernel", a, b], 10^-13],
     near[Total[k["arrow", a, ys, b]] 0.0001 - (k["arrow", a, -1, b] + k["arrow", a, 1.4, b]) 0.00005, k["opening", a, b, -1, 1.4], 10^-6]}], {True, True}, TestID -> "paths add up"]
VerificationTest[Flatten[Table[Module[{s = kind[0.4, 0.8], unit, reach, xs, cell, holes}, unit = Sqrt[s["parts", plane][[1]]["var"]]; reach = 9 Sqrt[Max[#var & /@ s["parts", plane]]];
    xs = Subdivide[-reach, reach, 400]; cell = (reach/200)^2; holes = unit {{-0.8, -0.2, -1.1, 0.9}, {0.1, 1, -0.3, 0.4}};
    near[Total[s["beam", plane, xs, xs], 2] cell, 1, 10^-9] && near[Total[s["image", plane, holes, xs, xs], 2] cell, s["click", plane, holes], 10^-9]],
    {kind, {GhostEntangled, GhostClassical, GhostThermal}}, {plane, {"position", "momentum"}}]], ConstantArray[True, 6], TestID -> "ghost images"]
VerificationTest[Module[{c = CondensateTrap[5000, 0.4, 1.1, 0.004, 0.9, 1.2], xs = Subdivide[-120., 120, 400], ys = Subdivide[-90., 90, 400]},
    Flatten[Table[With[{seen = c["column", xs, ys, t, flight]}, near[Total[seen["thermal"] + seen["core"], 2] 0.6 0.45/5000, 1, 10^-3]], {t, {0.5, 1.2}}, {flight, {0, 2}}]]],
  {True, True, True, True}, TestID -> "no atom is lost"]
VerificationTest[Module[{gas = FermiTrap[5000, 0.4, 1.1, 0.9, 1.2], xs = Subdivide[-120., 120, 400], ys = Subdivide[-90., 90, 400]},
    Join[{gas["chemical", 0] == gas["EF"], gas["energy", 0] == 3 gas["EF"]/4, gas["occupation", {0, 2 gas["EF"]}, 0] == {1, 0}, near[FermiIntegral[3, 1000.], 1000.^3/6 + 1000. Pi^2/6, 10^-3]},
      Table[near[Total[gas["column", xs, ys, t, 2], 2] 0.6 0.45/5000, 1, 10^-3], {t, {0, 0.3}}],
      {refused[gas["chemical", -1]], refused[gas["edge", -1]], refused[FermiIntegral[1, 0]], refused[FermiTrap[0, 1, 1]], refused[gas["energy", x]]}]],
  ConstantArray[True, 11], TestID -> "a Fermi gas"]
VerificationTest[Module[{even = ZenoDecay[2, 4], d = ZenoDecay[1.3, 4, 0.7]}, {Simplify[even["amplitude", 9/10] - Exp[-9/5] (1 + 9/5)], near[d["watched_rate", 0.3], -Log[d["watched", 1.5, 5]]/1.5, 10^-12]}],
  {0, True}, TestID -> "Zeno"]
VerificationTest[Module[{exact = N[WellsHarmonic[1]["psi", 400, {0, 1, 5}], 20], late = ZenoDecay[1/10, 1]["amplitude", {1, 25, 2000}]},
    {near[WellsHarmonic[1.]["psi", 400, {0, 1, 5}], exact, 10^-12], near[WellsHarmonic[1.]["psi", 7, 0.3], N[WellsHarmonic[1]["psi", 7, 3/10]], 10^-14],
     near[WellsHarmonic[1.]["psi", 1000, {-40, 0.5, 40, 50}], N[WellsHarmonic[1]["psi", 1000, {-40, 1/2, 40, 50}], 20], 10^-11],
     near[ZenoDecay[0.1, 1.]["amplitude", {1, 25, 2000}]/N[late, 20], 1, 10^-11]}], {True, True, True, True}, TestID -> "far along, in machine numbers"]
VerificationTest[Module[{h = Hydrogen[], fine = Hydrogen[1.], places = {0, 2, 60, 10000}, states = {{1, 0}, {3, 1}, {30, 29}, {100, 0}, {100, 50}, {100, 99}, {200, 199}}, big},
    big = Max[Abs[#], 10^-300] &;
    {Max[Table[Abs[fine["radial", s[[1]], s[[2]], N[places]] - N[h["radial", s[[1]], s[[2]], places], 20]]/Map[big, N[h["radial", s[[1]], s[[2]], places], 20]], {s, states}]] < 10^-10,
     Max[Table[Abs[h["polar", s[[1]], s[[2]], {-0.5, 0., 0.99, 1.}] - N[h["polar", s[[1]], s[[2]], {-1/2, 0, 99/100, 1}], 20]]/Map[big, N[h["polar", s[[1]], s[[2]], {-1/2, 0, 99/100, 1}], 20]],
       {s, {{0, 0}, {3, 2}, {3, -1}, {4, 4}, {200, 100}, {1000, 500}}}]] < 10^-10}], {True, True}, TestID -> "high hydrogen states in machine numbers"]
VerificationTest[Module[{p = BraggPulse[1, 6., 0.4]}, {near[Abs[p["amplitudes", 0, p["start"] + 10.^-12]["psi"]]^2, Boole[Thread[p["amplitudes"]["orders"] == -1]], 10^-12],
    refused[p["trace", {p["end"] + 2, p["end"] + 1}]], near[ZenoDecay[10.^-12, 1.]["amplitude", 10.^12], Exp[-0.5], 10^-11], near[ScatterBarrier[100., 30.]["T", 1.], 0, 10^-300]}],
  {True, True, True, True}, TestID -> "tiny steps and slow decays"]
VerificationTest[Table[With[{d = ZenoDecay[c[[1]], c[[2]], c[[3]]]}, {Abs[d["watched_rate", c[[4]]]/c[[5]] - 1] < 10^-11, Abs[d["watched", 10^9 c[[4]], 10^9] - Exp[-10^9 c[[4]] c[[5]]]] < 10^-11}],
    {c, {{0.5, 1., 0., 0.001, 2.4991669790417188*^-4}, {1.*^-12, 1., 0, 1, 3.6787944117146191*^-13}, {1, 1, 5, 1.*^-7, 4.9999998333332373*^-8}, {1.*^-9, 2., -3000., 0.001, 4.4218312328891555*^-13},
      {1, 1., 0, 1.*^-10, 4.9999999998333335*^-11}}}], ConstantArray[True, {5, 2}], TestID -> "looks so close that a survival rounds to 1"]
VerificationTest[{ZenoDecay[r, w, d]["watched_rate", t] === -Log[ZenoDecay[r, w, d]["survival", t]]/t, MachineNumberQ[ZenoDecay[1., 2]["watched", 3, 4]], MachineNumberQ[ZenoDecay[1., 2]["watched_rate", 3]]},
  {True, True, True}, TestID -> "a watched decay is a formula for symbols and a machine number for machine numbers"]
VerificationTest[Module[{g = GhostEntangled[1., 1.], cat = PhaseSpaceCat[1., 0.], trap = CondensateTrap[1000., 1., 1., 0.01], ys = {-1, 0, 1}, basis},
    basis["n_min"] = 0; basis["hbar"] = 1; basis["energy", n_] := n + 1/2; basis["x_matrix", i_, j_] := WellsHarmonic[1]["x_matrix", i, j];
    {Dimensions[g["beam", "position", 0, ys]], Dimensions[g["beam", "position", ys, 0]], Dimensions[cat["wigner", 0, ys]], Dimensions[trap["column", 0, ys, 0.5]["core"]],
     Superpose[basis, {1, 1}]["mean_x"] === Superpose[WellsHarmonic[1], {1, 1}]["mean_x"]}],
  {{1, 3}, {3, 1}, {1, 3}, {1, 3}, True}, TestID -> "one place beside a list, and a basis of one's own"]
VerificationTest[Module[{holes = {{-1, 1, -1, 1}}, g = GhostEntangled[1., 1.], ys = {-1, 0, 1}}, Dimensions[g["image", "position", holes, 0, ys]] === {1, 3} &&
    near[First[g["image", "position", holes, 0, ys]], g["image", "position", holes, 0, #] & /@ ys, 10^-15]], True, TestID -> "a ghost image along one line"]
VerificationTest[Module[{w = BraggEffectiveRabi[2, 0.3], p, out, area = 1.7},
    p = BraggPulse[2, 0.3, N[Pi]/w, "square", 0.1]; out = BraggPulse[2, area 10^4, 10.^-4, "square", 10^-5]["amplitudes"];
    {near[p["transfer", w/16], BraggTwoLevel[2, 0.3, p["width"], w/16], 0.02],
     near[Abs[out["psi"]]^2, BesselJ[(out["orders"] + 2)/2, area]^2, 10^-5]}], {True, True}, TestID -> "Bragg pulses, long and short"]
VerificationTest[Module[{p = BraggPulse[3, 15., 0.4], path, one}, path = p["trace", {-1, 0, p["end"]}, 0.17];
    one[step_] := BraggPulse[1, 6., 0.4, "step" -> step]["transfer", 0.1];
    {near[Last[path["rows"]], Abs[p["amplitudes", 0.17]["psi"]]^2, 10^-5], near[p["transfer", 0.17], p["transfer", -0.17], 10^-12], 11 < Abs[one[0.08] - one[0.005]]/Abs[one[0.04] - one[0.005]] < 24}],
  {True, True, True}, TestID -> "Bragg pulses, mirrored and of fourth order"]
VerificationTest[Module[{rate = 6., phase = 0.7, two, plain = BraggPulse[1, 0.4, 5.], moved, ladder},
    two = BraggPulse[1, 0.8, 5., "tones" -> {{1/2, rate, phase}, {1/2, -rate, -phase}}]; moved = BraggPulse[1, 0.4, 5., "tones" -> {{1, rate, phase}}];
    ladder = BraggPulse[1, 0.15, 60., "square", "tones" -> Table[{1, 8 i, 0}, {i, 0, 7}]]["amplitudes"];
    {near[two["drive", 0.3], two["envelope", 0.3] Cos[rate 0.3 + phase], 10^-14], near[moved["transfer", rate/4 + 0.05], plain["transfer", 0.05], 10^-6],
     near[two["transfer", rate/4], plain["transfer"], 0.02], Total[Abs[Pick[ladder["psi"], Thread[ladder["orders"] > 11]]]^2] > 0.05 && Abs[Last[ladder["psi"]]]^2 < 10^-12}],
  {True, True, True, True}, TestID -> "Bragg pulses of several tones"]

With[{x = N[PauliMatrix[1]], z = N[PauliMatrix[3]], one = N[IdentityMatrix[2]]},
  VerificationTest[refused[LindbladSteady[KroneckerProduct[x, x], {0.3 KroneckerProduct[z, one], 0.4 KroneckerProduct[one, z]}]], True, TestID -> "Two qubits remember their parity"]]
With[{d = N[(1 - Sqrt[2])/(1 + Sqrt[2])], c = Cos[1.]},
  VerificationTest[refused[LindbladSteady[N[{{0, 0}, {0, 0}}], {{{c, d}, {d, -c}}}]], True, TestID -> "Steady states are counted, whatever the basis"]]
VerificationTest[near[LindbladSteady[ConstantArray[0., {10, 10}], Table[Sqrt[If[k == 10, 1., 1.*^-9]] Normal[SparseArray[{1, k} -> 1., {10, 10}]], {k, 2, 10}]][[1, 1]], 1, 10^-6], True,
  TestID -> "Slow rates are no steady states"]

VerificationTest[{refused[WellsInfinite[-1]], refused[WellsInfinite[]], refused[WellsInfinite[1, "l" -> 2]], refused[WellsInfinite[1]["energy", 0]], refused[WellsInfinite[1]["enrgy", 1]],
    refused[WellsFinite[10, 1]["energy", 9]], refused[ScatterWell[1, 1]["T", 0]], refused[ScatterPiecewise[{1, 1}, {0, 1, 0}]], refused[GridDirichlet[8, 0, 1]["to_k", Range[8]]],
    refused[GridPeriodic[8, 1]["norm", Range[9]]], refused[Evolve2DSplitStep[Grid2DPeriodic[{12, 16}, 8], ConstantArray[0, {12, 16}], 0.1]], refused[Evolve2DSplitStep[Grid2DPeriodic[{16, 16}, 8], ConstantArray[0, {16, 16}], 0.1, "A" -> ConstantArray[0, {3, 16, 16}]]], refused[Hydrogen[]["psi", {2, 1}, 1, 1, 1]], refused[Hydrogen[]["r_matrix", n, 1, 2, 0]], refused[Evolve1DSplitStep[GridPeriodic[8, 1], ConstantArray[0, 8], 0.1]["step", ConstantArray[1, 8], n]],
    refused[LatticeOptical[v]], refused[ShorFactors[2, r, 15]], refused[WellsInfinite[-Infinity]], refused[CondensateTrap[100, 1, 1, a]["fraction", 0.5]], refused[Superpose[WellsFinite[10, 1], {1, 1}]["mean_x"]], refused[PhaseSpaceCat[0, Pi]], refused[Hydrogen[]["radial", 2, 2, 1]],
    refused[BellChsh[{1, 2}]], refused[EraserSlits[1, 1.5]], refused[GhostClassical[2.1, 1]], refused[HomProbabilities[1, "statistics" -> "anyons"]], refused[FramesPurity[ConstantArray[1, {3, 3}]]],
    refused[LatticeOptical[1.]["energy", 0, 13]], refused[GroverSearch[3, 4]], refused[ShorOrder[3, 15]], refused[IonsGate[1, 0]], refused[ZenoDriven[0]], refused[SpinRotation[0.3, 1]], refused[SpinKernel[1, 2]], refused[SpinMoments[{0, 0}]], refused[SpinEvolve[{1, 0}, 1, {0, 0, 1}, {{0, 1, 0}, {0, 0, 0}, {0, 0, 0}}]],
    refused[CondensateTrap[1, 1, 1, -1]], refused[TeleportFix[{0, 0, 1}, 4]], refused[TeleportRegister[{1, 0}, {0, 0}]], refused[TeleportIntact[1, 0]], refused[BraggPulse[1, 1, 1, "round"]], refused[BraggPulse[1, 1, 1, "tones" -> {}]], refused[BraggPulse[1, 1, 1, "tones" -> {{1, 0}}]], refused[BraggPulse[1, 1, 1, "tones" -> {{1, Infinity, 0}}]], refused[BraggPulse[1, 1, 1, "zeros" -> 0]], refused[Superpose[WellsInfinite[1], {0, 0}]]},
  ConstantArray[True, 44], TestID -> "wrong input is refused"]

VerificationTest[Module[{h = {{1, I, 0}, {-I, 2, 1}, {0, 1, 0}}, out, exact},
    out = MatrixEigh[N[h]]; exact = MatrixEigh[{{0, -I}, {I, 0}}];
    {near[h . out["vectors"], out["vectors"] . DiagonalMatrix[out["values"]], 10^-13], near[ConjugateTranspose[out["vectors"]] . out["vectors"], IdentityMatrix[3], 10^-13], OrderedQ[out["values"]],
     exact === <|"values" -> {-1, 1}, "vectors" -> {{1, 1}, {-I, I}}/Sqrt[2]|>}], {True, True, True, True}, TestID -> "eigenvectors of a Hermitian matrix"]
VerificationTest[Module[{s = PauliMatrix[Range[3]], out}, out = MatrixEigh[N[Total[MatrixKron[#, #] & /@ s]]];
    {near[out["values"], {-3, 1, 1, 1}, 10^-14], near[ConjugateTranspose[out["vectors"]] . out["vectors"], IdentityMatrix[4], 10^-13]}], {True, True}, TestID -> "equal levels have orthogonal states"]
VerificationTest[{Simplify[LindbladSteady[{{d, w}, {w, -d}}/2, {{{0, Sqrt[g]}, {0, 0}}}][[2, 2]] - w^2/4/(d^2 + g^2/4 + w^2/2), g > 0],
    Simplify[LindbladEvolve[ConstantArray[0, {2, 2}], {{{0, Sqrt[g]}, {0, 0}}}, {1, 1}/Sqrt[2], {t}][[1]] - {{1 - Exp[-g t]/2, Exp[-g t/2]/2}, {Exp[-g t/2]/2, Exp[-g t]/2}}, g > 0],
    FullSimplify[FockCoherent[a, 4]["lost"] + Total[Abs[FockCoherent[a, 4]["psi"]]^2], a > 0], CavityJaynesCummings[g]["levels", 3], FockPoisson[m, 2]},
  {0, {{0, 0}, {0, 0}}, 1, {-2 Sqrt[g^2], 2 Sqrt[g^2]}, Exp[-m] m^2/2}, TestID -> "an atom that glows, coherent light and a cavity, as formulas"]
VerificationTest[{CoolingTrap[d, s]["kT"], FullSimplify[CoolingTrap[-Sqrt[1 + 6 s]/2, s]["kT"] - CoolingColdest[s]["kT"], s > 0], CoolingTrap[1, 1]["kT"],
    FullSimplify[-D[CoolingTrap[-d, s, "k" -> 2]["force", {0, 0, 0}, {0, 0, v}][[3]], v] - CoolingTrap[-d, s, "k" -> 2]["damping"] /. v -> 0, d > 0 && s > 0]},
  {-(1 + 6 s + 4 d^2)/(8 d), 0, Infinity, 0}, TestID -> "light that cools, as formulas"]
VerificationTest[{FockBeatWeight[0, 0, 0], FockBeatWeight[2, 0, 0]["weight"], FockBeatWeight[1/2, 1/2, 1/2]["weight"],
    FockBeatWeight[1/2, 1/2, 0]["weight"], refused[FockBeatWeight[1, 0, 1]]},
  {<|"weight" -> 0, "intensity" -> 1/4, "offset" -> 1/4|>, 1, 1, 1/2, True}, TestID -> "the beat between two modes retains their correlation"]
VerificationTest[Module[{a = FockLower[30], cat, rho, closed = PhaseSpaceCat[1.5, 0, 1], rate = Sqrt[0.4], size = 12, b, h, late},
    cat = Normalize[FockCoherent[1.5, 30]["psi"] + FockCoherent[-1.5, 30]["psi"]];
    rho = First[LindbladEvolve[0 a, {a}, cat, {0.5}]];
    b = FockModes[{2, size}]; h = 0.5 (Transpose[b[[1]]] . b[[2]] + Transpose[b[[2]]] . b[[1]]) + 0.2 (b[[2]] + Transpose[b[[2]]]);
    late = LindbladSteady[h, {b[[1]], 0.8 b[[2]]}];
    {near[DensityPurity[rho], closed["purity", 0.5], 10^-11], near[Re[DensityExpect[rho, Transpose[a] . a]], closed["mean_n", 0.5], 10^-11],
     near[LindbladEvolve[h, {b[[1]], 0.8 b[[2]]}, late, {2}][[1]], late, 10^-11], near[LindbladStepper[h, {b[[1]]}, 0.5]["step", late, 2], LindbladEvolve[h, {b[[1]]}, late, {1.}][[1]], 10^-12]}],
  {True, True, True, True}, TestID -> "a cat that leaks, and a cavity that settles"]
VerificationTest[BlockRandom[SeedRandom[1]; Module[{h = {{0.5, 0.5}, {0.5, -0.5}}, up = {{0, 1}, {0, 0}}, mean},
    mean = Mean[Table[DensityPure[First[LindbladTrajectory[h, {up}, {1, 0}, {2}, RandomReal]["states"]]], 400]];
    near[mean, First[LindbladEvolve[h, {up}, {1, 0}, {2.}]], 0.1]]], True, TestID -> "single runs on average"]
VerificationTest[With[{run = LindbladTrajectory[{{0, 0}, {0, 0}}, {{{0, 1}, {0, 0}}}, {0, 1}, {700, 2000}, 0 &]}, run["clicks"] === {} && near[Abs[run["states"]], {{0, 1}, {0, 1}}, 10^-12]],
  True, TestID -> "a run without a click, when nothing is left of its norm"]
VerificationTest[Module[{h = {{0.4, 0.3 - 0.2 I}, {0.3 + 0.2 I, -0.4}}, l = {{0.2, 0.7}, {0.1 I, -0.3}}, f = {{0, 1}, {1, 0}}, rho = {{0.7, 0.2 I}, {-0.2 I, 0.3}}, far, rule, off, watch, out},
    far = Sqrt[5 + {-1, 1} Sqrt[10.]];    (* Gauss and Hermite's rule for five points: every noise there can be *)
    rule = Join[{{0, 8/15.}}, Flatten[Table[{s far[[k]], (7 - (-1)^k 2 Sqrt[10.])/60}, {s, {1, -1}}, {k, 2}], 1]];
    off = Table[With[{m = LindbladMonitor[h, {l}, dt, 0.7, {f}]}, Max[Abs[Total[#[[2]] m["step", rho, #[[1]], 0.6]["state"] & /@ rule] - First[LindbladEvolve[h + 0.6 f, {l}, rho, {dt}]]]]], {dt, {0.2, 0.1}}];
    watch = LindbladMonitor[h, {l, 0.4 f}, 0.05]; out = watch["step", {1, 2 I}, {0.4, -1.1}];
    {off[[2]] < 10^-4 && off[[1]]/off[[2]] > 5, near[Norm[out["state"]], 1, 10^-13], near[watch["follow", {1, 2 I}, out["record"]], out["state"], 10^-13],
     near[watch["step", DensityPure[{1, 2 I}], {0.4, -1.1}]["state"], DensityPure[out["state"]], 10^-12],
     near[LindbladMonitor[h, {l, f}, 0.1, 0]["step", rho, {1, -1}]["state"], First[LindbladEvolve[h, {l, f}, rho, {0.1}]], 10^-12],    (* nobody watching *)
     near[LindbladMonitor[h, {}, 0.1]["step", {1, 2 I}, {}]["state"], MatrixExp[-0.1 I h] . {1, 2 I}/Sqrt[5], 10^-12],
     (* A large part of a jump that tells nothing moves the record alone, however far the likelihoods go. *)
     Table[With[{few = LindbladMonitor[0. h, {l0}, 1]["step", from, {0.3}], much = LindbladMonitor[0. h, {l0 + 20 IdentityMatrix[2]}, 1]["step", from, {0.3}]},
       near[much["record"] - few["record"], {40}, 10^-11] && near[much["state"], few["state"], 10^-9]], {l0, {{{0., 0}, {0, 0}}, {{0, 1.}, {1, 0}}}}, {from, {{1, 0}, {{0.7, 0.1}, {0.1, 0.3}}}}],
     refused[LindbladMonitor[0. h, {{{0, 1.*^5}, {1.*^5, 0}}}, 1]["step", {1, 0}, {0}]]}],
  {True, True, True, True, True, True, {{True, True}, {True, True}}, True}, TestID -> "watched all the time, on average and in one run"]
VerificationTest[Module[{o = FeedbackOscillator[k, e, q, w, m, h], v, positive = {k > 0, 0 < e < 1, q > 0, w > 0, m > 0, h > 0}, c, s, drift, noise},
    v = o["variances"]; c = o["control", g, r]; s = {{c["wander"]["xx"], c["wander"]["xp"]}, {c["wander"]["xp"], c["wander"]["pp"]}};
    drift = {{0, 1/m}, {-m (w^2 + r), -g}}; noise = 2 Sqrt[e k] {v["xx"], v["xp"]};
    {FullSimplify[{2 v["xp"]/m - 4 e k v["xx"]^2, -2 m w^2 v["xp"] + h^2 (k + q) - 4 e k v["xp"]^2, v["pp"]/m - m w^2 v["xx"] - 4 e k v["xx"] v["xp"]}, positive],
     FullSimplify[drift . s + s . Transpose[drift] + KroneckerProduct[noise, noise], Join[positive, {g > 0, r > 0}]],
     FullSimplify[v["xx"] v["pp"] - v["xp"]^2 - h^2/4/o["purity"]^2, positive],
     Simplify[Limit[FeedbackOscillator[k]["floor"], k -> 0]]}],
  {{0, 0, 0}, {{0, 0}, {0, 0}}, 0, 1/2}, TestID -> "the filter's equations and the loop's, as formulas"]
VerificationTest[Module[{o = FeedbackOscillator[k, e, q, w, m, h], c = FeedbackOscillator[3/10, 3/5, 1/20, 13/10, 7/10, 7/5]["control", 3/10], price, turn, all, after},
    price = 1/(7/5 (9/100 - 2 c["stiffness"]));    (* of the force squared, for which this gain is the best *)
    turn = {{Cos[w d], Sin[w d]/(m w)}, {-m w Sin[w d], Cos[w d]}, {Sin[w d]/w, (1 - Cos[w d])/(m w^2)}};
    all = turn . DiagonalMatrix[{h/(2 m w), h m w/2}] . Transpose[turn] + DiagonalMatrix[{0, 0, d/(4 e k)}]
      + h^2 (k + q) Integrate[KroneckerProduct[#, #] &[{Sin[w t]/(m w), Cos[w t], (1 - Cos[w t])/(m w^2)}], {t, 0, d}];
    after = o["stepper", d]["follow", o["thermal"], 0];
    {Max[Abs[Last[RiccatiSolve[N[{{{0, 10/7}, {-1183/1000, 0}}, {{0}, {1}}}, 40], N[{DiagonalMatrix[{1183/2000, 5/7}], {{price}}}, 40]]]/price - {7/10 c["stiffness"], 3/10}]] < 10^-20,
     FullSimplify[{after["xx"], after["pp"], after["xp"]} - {all[[1, 1]] - all[[1, 3]]^2/all[[3, 3]], all[[2, 2]] - all[[2, 3]]^2/all[[3, 3]], all[[1, 2]] - all[[1, 3]] all[[2, 3]]/all[[3, 3]]}]}],
  {True, {0, 0, 0}}, TestID -> "the best force from its Riccati equation, and a step from its integrals"]
VerificationTest[Module[{o = FeedbackOscillator[1/2, 1, 1/10], s, a}, s = o["thermal", 1]; a = o["stepper", 1/10]["step", s, 1/2, 1/5];
    {Union[FullSimplify[Values[o["stepper", 1/10]["follow", s, a["record"], 1/5] - a["state"]]]], o["energy", s], refused[FeedbackOscillator[0]], refused[FeedbackOscillator[1, 2]], refused[o["control", 0]], refused[o["control", 1, -2]],
     refused[o["stepper", 0]], refused[o["energy", <|s, "xx" -> 1/100|>]], refused[LindbladMonitor[{{0, 0}, {0, 1}}, {{{0, 1}, {0, 0}}}, 1/10, 2]], refused[LindbladMonitor[{{0, 0}, {0, 1}}, {{{0, 1}, {0, 0}}}, 1/10]["step", {1, 0}, {1, 2}]]}],
  {{0}, 3/2, True, True, True, True, True, True, True, True}, TestID -> "a record leads to its state, exactly, and wrong input is refused"]
VerificationTest[Module[{f = FockFermions[3], out = FockBeamSplitter[{0, 0, 0, 0, 1, 0, 0, 0, 0}, {3, 3}, Pi/4]},
    {Table[f[[i]] . Transpose[f[[j]]] + Transpose[f[[j]]] . f[[i]] === KroneckerDelta[i, j] IdentityMatrix[8], {i, 3}, {j, 3}] // Flatten // Union, Simplify[Abs[out["psi"][[{3, 5, 7}]]]^2], out["lost"],
     DensityEntropy[DensityReduce[{1, 0, 0, 1}, {2, 2}, 1]]}], {{True}, {1/2, 0, 1/2}, 0, 1}, TestID -> "fermions, two photons on a beam splitter, a shared bit"]
VerificationTest[{refused[MatrixEigh[{{0, 1}, {0, 0}}]], refused[MatrixEvolve[IdentityMatrix[2], {0, 0}, 1]], refused[DensityReduce[{1, 0, 0, 0}, {2, 3}, 1]], refused[DensityReduce[{1, 0, 0, 0}, {2, 2}, 0]],
    refused[DensityPurity[{{0, 0}, {0, 0}}]], refused[LindbladSteady[{{0, 0}, {0, 0}}, {{{1, 0}, {0, -1}}}]], refused[LindbladSteady[{{0., 1.}, {1., 0.}}, {}]], refused[LindbladEvolve[{{0, 0}, {0, 0}}, {}, {1, 0}, {2, 1}]],
    refused[LindbladTrajectory[{{0, 0}, {0, 0}}, {}, {1, 0}, {1}, 1 &]], refused[FockLower[0]], refused[FockModes[{}]], refused[FockBeamSplitter[{1, 0}, {2}, 1]], refused[FockFermions[9]],
    refused[CavityJaynesCummings[0]], refused[CavityJaynesCummings[1]["levels", -1]]}, ConstantArray[True, 15], TestID -> "small systems refuse wrong input"]

VerificationTest[Module[{g = GridPeriodic[128, 20], v, c, still},
    v = g["x"]^2/2; c = Solve1DCondensate[v, g, 10];
    still = Evolve1DSplitStep[g, v, 0.002, "g" -> 10]["step", c["psi"], 200];
    {near[{c["mu"], c["energy"]}, {3.10724309, 1.94712722}, 2 10^-8], near[2 c["kinetic"] - 2 c["potential"] + c["interaction"], 0, 10^-9], near[Abs[still], c["psi"], 10^-6],
     near[Solve1DCondensate[0 v, g, -4]["mu"], -2, 10^-6],
     (* two deep wells far apart: with ever so little attraction the atoms are all in one *)
     With[{near1 = GridPeriodic[128, 16]}, Abs[2 Total[Solve1DCondensate[(near1["x"]^2 - 9)^2/2., near1, -1.*^-5]["psi"]^2 UnitStep[near1["x"] - 10^-9]] near1["dx"] - 1] > 0.998]}], {True, True, True, True, True}, TestID -> "a condensate in a trap, and one that holds itself together"]
VerificationTest[Module[{g = GridPeriodic[64, 16], wave, free, turned, two, h = {{2/5, 3/10 - I/5}, {3/10 + I/5, -1/10}}},
    wave = PacketsFreeGaussian[1., -1., 1.2]["psi", g["x"]];
    free = Evolve1DSplitStep[g, ConstantArray[0, 64], 0.02]["step", wave, 40]; turned = MatrixEvolve[N[h], {1, 0}, 0.8];
    two = Evolve1DCoupled[g, h, 0.02]["step", {wave, 0 wave}, 40];
    near[two, {turned[[1]] free, turned[[2]] free}, 10^-12]], True, TestID -> "levels that turn as the wave spreads"]
VerificationTest[Module[{s = SpinMatrices[3/2], h, late, w = 1.7, field = 0.9},
    h[t_] := field (Cos[w t] s["x"] + Sin[w t] s["y"]) + 0.4 s["z"];
    late = LevelsEvolve[h, {1, 0, 0, 0}, {2}][[1]];
    {s["x"] . s["y"] - s["y"] . s["x"] === I s["z"], s["x"] . s["x"] + s["y"] . s["y"] + s["z"] . s["z"] === 15/4 IdentityMatrix[4],
     near[late, Exp[-2. I w Range[3/2, -3/2, -1]] MatrixEvolve[field s["x"] + (0.4 - w) s["z"], {1, 0, 0, 0}, 2], 10^-8]}],
  {True, True, True}, TestID -> "a spin in a field that goes round"]
(* A clock may count from 1970. The steps are then shorter than what it can tell apart, and still have to add up (issue 60). *)
VerificationTest[Module[{h = {{0.3, 0.4 - 0.5 I}, {0.4 + 0.5 I, -0.2}}, late = 1.7*^9, w = 1.*^5, counted, field, keeps},
    counted[f_] := Module[{left = 50000}, If[left-- > 0, f[#], Abort[]] &];
    field[start_] := counted[w {{0.2, 0.45 Exp[-I w (# - start)]}, {0.45 Exp[I w (# - start)], -0.2}} &];
    keeps[times_] := near[LevelsEvolve[counted[h &], {0.6, 0.8 I}, times, "start" -> late], MatrixEvolve[h, {0.6, 0.8 I}, #] & /@ (times - late), 10^-14];
    CheckAbort[{And @@ keeps /@ (late + {{0, 2.^-22}, {1.*^-6}, {2.*^-5, 1.*^-3}}),
      near[LevelsEvolve[field[1000.], {1, 0}, {1000. + 1.*^-4}, "start" -> 1000.], LevelsEvolve[field[0.], {1, 0}, {1000. + 1.*^-4 - 1000.}], 10^-8],
      (* Nor does a start long ago blur what is short now. *)
      near[LevelsEvolve[counted[Boole[# > 0] {{0, 1}, {1, 0}} &], {1, 0}, {0, 1.*^-3, 1}, "start" -> -1.*^16], {Cos[#], -I Sin[#]} & /@ {0, 1.*^-3, 1}, 10^-14],
      refused[LevelsEvolve[counted[h &], {1, 0}, {2}, "start" -> 1, "step" -> 1.*^-17]]}, "no end to the steps"]],
  {True, True, True, True}, TestID -> "levels from a late start"]
VerificationTest[Module[{places = {-1, -0.3, 0.4, 1}, turn},
    turn = LevelsFollow[{{Cos[#], Sin[#]}, {Sin[#], -Cos[#]}} &, Range[0, 8] Pi/4]["vectors"];
    {near[Last[LevelsFollow[{{#, 0}, {0, -#}} &, places]["values"]], {1, -1}, 10^-9], near[Last[LevelsFollow[{{#, 10^-6}, {10^-6, -#}} &, places]["values"]], {-1, 1}, 10^-9],
     near[Last[turn], -First[turn], 10^-12]}], {True, True, True}, TestID -> "lines that cross, lines that turn away, and a half that turns round once"]
VerificationTest[Module[{row = HubbardChain[2, 2, 1, 4], ring = HubbardChain[4, 4, 1, 4, True], low},
    low = ring["ground"];
    {row["states"], near[row["ground"]["energy"], 2 - Sqrt[8], 10^-13], near[Abs[row["evolve", {1, 0, 0}, 0.5]]^2, {0.7140334, 0.2439204, 0.0420462}, 10^-7], near[low["energy"], -3.97651301, 10^-8],
     near[ring["variance", low["psi"]], 0.3381432, 10^-8], near[ring["coherence", low["psi"]][[1, 2]], 0.83520732, 10^-8], near[Total[ring["momentum", low["psi"], Range[4] Pi/2]], 4, 10^-12],
     Simplify[row["numbers", {a, b, 0}] - {2 a^2 + b^2, b^2}/(a^2 + b^2), Element[a | b, Reals]], HubbardLobe[Sqrt[2] - 1] // Simplify}],
  {{{2, 0}, {1, 1}, {0, 2}}, True, True, True, True, True, True, {0, 0}, 3 - 2 Sqrt[2]}, TestID -> "bosons on a few sites"]
VerificationTest[With[{g = GridPeriodic[8, 1], v = ConstantArray[0, 8]}, {refused[Solve1DCondensate[v, g, x]], refused[Solve1DCondensate[{1, 2}, g, 1]], refused[Solve1DCondensate[v, GridDirichlet[8, 0, 1], 1]],
    refused[Solve1DCondensate[{0, 0, 0}, GridPeriodic[3, 1], 1]], refused[Evolve1DCoupled[g, {{0, 1}, {2, 0}}, 1]], refused[Evolve1DCoupled[g, {{0, 1}}, 1]], refused[Evolve1DCoupled[g, {{0}}, 1]["step", {v, v}]],
    refused[SpinMatrices[0.3]], refused[LevelsEvolve[{{0, 1}, {0, 0}} &, {1, 0}, {1}]], refused[LevelsEvolve[IdentityMatrix[2] &, {1, 0}, {1, 0}]], refused[LevelsEvolve[IdentityMatrix[3] &, {1, 0}, {1}]],
    refused[LevelsFollow[IdentityMatrix[2] &, {}]], refused[HubbardChain[0, 2]], refused[HubbardChain[2, 2, -1]], refused[HubbardChain[9, 9]], refused[HubbardChain[1, 201]], refused[HubbardChain[2, 2]["numbers", {1, 0}]], refused[HubbardLobe[1/2, 0]]}],
  ConstantArray[True, 18], TestID -> "condensates, levels and sites refuse wrong input"]

VerificationTest[
  Module[{err},
    err = Table[With[{y = FluidDampedMode[1, 1, 1, 0, 1/n, n]}, Norm[{y["q"], y["p"]} - {2, -1}/E]], {n, {16, 32, 64}}];
    {Max[Abs[Most[err]/Rest[err] - 4]] < 0.02, refused[FluidDampedMode[1, -1, 1, 0, 1/10, 1]]}],
  {True, True}, TestID -> "A critically damped wave"]

(* A flat quantum fluid. *)
VerificationTest[With[{p = FluidVortexPair[1, 0, -1, 0, -2 Pi, Pi]},
    {Lookup[p, {"x1", "y1", "x2", "y2", "distance", "omega"}], refused[FluidVortexPair[1, 0, 1, 0, 1, 0]]}],
  {{0, -1, 0, 1, 2, -1/2}, True}, TestID -> "two negative vortices turn clockwise"]
VerificationTest[With[{p = Flatten[ConstantArray[{0, Pi/2, -Pi/2, Pi}, 3]]},
    {FluidWorldlines[p, {2, 2, 3}]["paths"], FluidWorldlines[-p, {2, 2, 3}]["paths"]}],
  With[{path = Table[{1/2, 1/2, t}, {t, 0, 2}]}, {{path}, {Reverse[path]}}], TestID -> "a vortex changes direction under conjugation"]
VerificationTest[With[{loop = Flatten[Table[ArcTan[(x - 1)^2 + (t - 1)^2 - 1/2, y - 1/2], {t, 0, 2}, {y, 0, 1}, {x, 0, 2}]]},
    FluidWorldlines[loop, {3, 2, 3}]["paths"]],
  {{{1/2, 1/2, 1}, {1, 1/2, 1/2}, {3/2, 1/2, 1}, {1, 1/2, 3/2}, {1/2, 1/2, 1}}}, TestID -> "a pair between two empty pictures closes a loop"]
VerificationTest[With[{pairs = Flatten[Table[ArcTan[(x - 1)^2 + t (2 - t) - 1/2, y - 1/2], {t, 0, 2}, {y, 0, 1}, {x, 0, 2}]]},
    {FluidWorldlines[pairs, {3, 2, 3}]["paths"][[All, All, 3]], FluidWorldlines[Drop[pairs, {7, 12}], {3, 2, 2}]["paths"][[All, All, 3]]}],
  {{{0, 1/2, 0}, {2, 3/2, 2}}, {{1, 0}, {0, 1}}}, TestID -> "missing the empty middle picture makes two pairs look like one"]
VerificationTest[Module[{wave, lines},
    wave = N[Flatten[Table[ArcTan[Sin[Pi (x - 1/4 + t/2)/2], Sin[Pi (y - 1/4)/2]], {t, 0, 1}, {y, 0, 3}, {x, 0, 3}]]];
    lines = FluidWorldlines[wave, {4, 4, 2}, True];
    {Length[lines["paths"]], First[lines["paths"]], lines["ambiguous"], lines["masked"]}],
  {4, {{1/2, 1/2, 0}, {0, 1/2, 1/2}, {7/2, 1/2, 1}}, {}, {}}, TestID -> "a vortex passes through a periodic seam"]
VerificationTest[With[{cube = {2, 2, 2}},
    {FluidWorldlines[PadRight[{Pi - 10^-13}, 8], cube]["ambiguous"], FluidWorldlines[{0, 0, 0, 0, 2, -2, -2, 2}, cube]["ambiguous"],
     Values[FluidWorldlines[PadRight[{Pi, Indeterminate}, 12], {3, 2, 2}]]}],
  {{{0, 0, 0}}, {{0, 0, 0}}, {{}, {}, {{0, 0, 0}, {1, 0, 0}}}}, TestID -> "a half turn or four crossings leave a cell ambiguous, a missing phase masks it"]
VerificationTest[With[{cube = {2, 2, 2}, p = ConstantArray[0, 8]},
    {refused[FluidWorldlines[p, cube, True]], refused[FluidWorldlines[p, {2, 2, 2.}]], refused[FluidWorldlines[p, {1, 4, 2}]],
     refused[FluidWorldlines[Rest[p], cube]], refused[FluidWorldlines[Partition[p, 4], cube]], refused[FluidWorldlines[PadRight[{Infinity}, 8], cube]],
     refused[FluidWorldlines[PadRight[{Pi + 1/10}, 8], cube]]}],
  ConstantArray[True, 7], TestID -> "worldlines require a sampled volume of principal phases"]
VerificationTest[Module[{s = <|"short" -> 3, "long" -> 2|>, t = 0},
    Do[s = FluidNextGap[s["short"], s["long"], prefer]; t += s["gap"], {prefer, {True, False, True, True, True}}];
    {t, Values[FluidNextGap[s["short"], s["long"], True]], FluidNextGap[0, 2^32 - 1, False]["long"],
      refused[FluidNextGap[-1, 1, False]], refused[FluidNextGap[0, 2^32, True]], refused[FluidNextGap[1, 1, 1]]}],
  {7, {0, 0, 0}, 2^32 - 2, True, True, True}, TestID -> "both gap counts run out at the same final time for any preferences"]
VerificationTest[refused[FluidLink[{<|"x" -> 0, "y" -> 0, "sign" -> I|>}, {}, 1]], True,
  TestID -> "a vortex sign must be plus or minus one"]
VerificationTest[Module[{a = <|"x" -> 0, "y" -> 0, "sign" -> 1|>, b, c},
    b = Join[a, <|"x" -> 1|>]; c = Join[a, <|"x" -> 5/4|>];
    {Values[FluidLink[{a, c}, {b}, 1]], Values[FluidLink[{b}, {c, a}, 1]], FluidLink[{a}, {Join[a, <|"sign" -> -1|>]}, 1]["before"],
     Values[First[FluidLink[{a}, {Join[b, <|"x" -> -9|>]}, 1, {10, 4}]["links"]]], refused[FluidLink[{}, {}, 1, {2, 4}]]}],
  {{{}, {1, 1}, {2}}, {{}, {2}, {1, 1}}, {0}, {1, 1, 1, 0}, True}, TestID -> "vortex links need a single choice in both directions"]
VerificationTest[Module[{a = <|"x" -> 0, "y" -> 0, "sign" -> 1|>, b, c, found},
    b = {Join[a, <|"x" -> -1|>], Join[a, <|"x" -> 1|>]};
    c = Append[b, Join[a, <|"x" -> 19/2|>]];
    found = FluidNearest[{a}, c, 1, {10, 4}];
    {FluidNearest[{a}, b, 1]["links"], FluidNearest[b, {a}, 1]["links"], Values[First[found["links"]]], found["before"], found["after"],
      refused[FluidNearest[{}, {}, 1, {2, 4}]]}],
  {{}, {}, {1, 3, -1/2, 0}, {3}, {1, 1, 1}, True}, TestID -> "nearest links drop ties at either end and keep a closer candidate across a seam"]
VerificationTest[Module[{v, a, pair, point},
    v[x_, y_] := <|"x" -> x, "y" -> y, "sign" -> 1|>;
    a = {v[0., 0.]}; point = {v[1., 5.]};
    And @@ Table[
      And @@ Flatten[Table[
        pair = (v @@ (scale #) &) /@ fixture[[1]];
        Values[method[a, pair, scale fixture[[2]]]] === {{}, {2}, {1, 1}} &&
        Values[method[pair, a, scale fixture[[2]]]] === {{}, {1, 1}, {2}},
        {scale, {1., 2.^600, 2.^-600}}, {fixture, {{{{47, 28}, {52, 17}}, 60.}, {{{7, 6}, {9, 2}}, Sqrt[85.]}}}]] &&
      method[a, point, Sqrt[26.]]["before"] === {1} &&
      method[a, point, Sqrt[26.] - 2.^-50]["before"] === {0},
      {method, {FluidLink, FluidNearest}}] &&
    FluidNearest[a, {v[1., 2.^-26], v[1., 0.]}, 1.]["links"][[1, "j"]] == 2],
  True, TestID -> "vortex admission rounds the root while nearest ranks the squares"]
VerificationTest[Module[{r = FluidGas[Grid2DPeriodic[16, 16], g, n, m, h], flat, positive = {g > 0, n > 0, m > 0, h > 0, k > 0, t > 0, w > 0, a > 0}, c}, flat = FluidFlat[a, w, m, h]; c = r["speed"];
    {FullSimplify[r["healing"] c m/h, positive], FullSimplify[flat["strength"] - Sqrt[8 Pi] a/flat["thickness"], positive], FullSimplify[r["frequency", k]^2 - (c k)^2 (1 + (k r["healing"])^2/4), positive]}],
  {1, 0, 0}, TestID -> "a flat quantum fluid, as formulas"]
VerificationTest[Module[{gas = FluidGas[Grid2DPeriodic[{16, 8}, {20, 30}], 0.9, 1.2, 0.8, 1.1], psi, drift},
    psi = Table[Exp[2. Pi I (i/16 - j/8)], {i, 0, 15}, {j, 0, 7}]; drift = gas["motion", psi];
    {near[drift["vx"], 1.1 2 Pi/(0.8 20), 10^-12], near[drift["vy"], -1.1 2 Pi/(0.8 30), 10^-12],
     drift["internal"] < 10^-24, refused[gas["motion", 0 psi]]}],
  {True, True, True, True}, TestID -> "a plane wave has only the motion of the centre of mass"]
VerificationTest[Module[{grid = Grid2DPeriodic[64, 64, {3, -5}], gas, V, inside, want, start, found, psi, first, norm, open, stepper, watch, push},
    gas = FluidGas[grid, 2, 1/2]; V = FluidBox[grid, 48, 5]; inside = 1 - UnitStep[V - 0.02];
    want = {<|"x" -> -7.3, "y" -> 6.2, "sign" -> 1|>, <|"x" -> 12.4, "y" -> -14.6, "sign" -> -1|>, <|"x" -> 18., "y" -> 9.1, "sign" -> -1|>};
    start = gas["imprint", gas["settle", Sqrt[Clip[(1 - V)/2, {0, 1}]], V, 12], want, 48];
    found = SortBy[gas["vortices", start, inside], #x &];
    psi = gas["settle", start, V, 3]; first = gas["energy", psi, V]; norm = grid["norm", psi];
    stepper = open = Evolve2DSplitStep[grid, V, 1/4, "g" -> 2]; watch = gas["loop", 0.05 Exp[-(#/0.75)^6] &, 1/2];
    Do[psi = stepper["step", psi, 2]; {push, watch} = watch["look", Abs[psi]^2]; stepper = open["potential", V + push], {60}];
    {found[[All, "sign"]], Max[Abs[Values[found] - Values[want]]] < 0.1, FluidLikeness[want], gas["energy", psi, V] < first - 0.01, Length[gas["vortices", psi, inside]], near[grid["norm", psi], norm, 10^-10]}],
  {{1, -1, -1}, True, 2/3, True, 3, True}, TestID -> "a loop calms a fluid and leaves its vortices"]
VerificationTest[Module[{grid = Grid2DPeriodic[{32, 64}, {20, 30}], gas, ripple, psi, U, W, parts, flux, held, wild, hill, at, k = {0.1, 1, 1.7}},
    gas = FluidGas[grid, 0.9, 1.2, 0.8, 1.1];
    ripple[a_, b_, by_] := by Table[Cos[2. Pi (a i/32 + b j/64) + a - b/3], {i, 0, 31}, {j, 0, 63}];
    psi = 1.1 + ripple[1, 0, 0.1] + ripple[1, 2, 0.08] + I (ripple[0, 1, 0.1] + ripple[2, -1, 0.05]); U = ripple[1, 1, 0.2]; W = ripple[2, 1, 0.1];
    parts = gas["spectra", psi]; flux = gas["flux", psi, {0.4, 0.9}, U, W];
    held = gas["flux", Evolve2DSplitStep[grid, U + W, # 0.004, 0.8, 1.1, "g" -> 0.9]["step", psi], {0.4, 0.9}]["held"] & /@ {-1, 1};
    SeedRandom[1]; wild = RandomComplex[{-1 - I, 1 + I}, {32, 64}];
    hill = 0.3 Outer[Exp[-(#1^2 + #2^2)/(2 1.6^2)] &, grid["x"], grid["y"]]; at = gas["spectra_at", Sqrt[1.2] Exp[I hill], k];
    {near[Total[Total[parts /@ {"vortical", "sound", "pressure", "squeezed"}]] parts["k"][[2]], gas["energy", psi], 10^-7],
     near[Total[flux /@ {"up", "pressure", "beams", "loop"}], (Last[held] - First[held])/0.008, 2 10^-3], Total[gas["vortices", wild][[All, "sign"]]],
     near[at["sound"], 1.2 1.1^2/0.8 Pi 1.6^4 0.09 k^3 Exp[-(1.6 k)^2], 10^-6], Max[Abs[at["vortical"]]] < 10^-7}],
  {True, True, 0, True, True}, TestID -> "a fluid's energies and the flow between its scales add up"]
VerificationTest[Module[{gas = FluidGas[Grid2DPeriodic[8, 8]], k = {0.1, 1., 10.}, mode},
    mode = gas["bogoliubov", k];
    {near[mode["u"]^2 - mode["v"]^2, {1, 1, 1}, 10^-12], near[(mode["u"] - mode["v"])^2, mode["structure"], 10^-12],
     near[gas["frequency", k] mode["structure"], k^2/2, 10^-12], refused[gas["bogoliubov", {1, 0}]], refused[gas["bogoliubov", Infinity]]}],
  {True, True, True, True, True}, TestID -> "Bogoliubov modes and the static structure factor"]
VerificationTest[Module[{grid = Grid2DPeriodic[{16, 32}, {20, 30}], gas, one = ConstantArray[1, {16, 32}], v = <|"x" -> 1, "y" -> 1, "sign" -> 1|>}, gas = FluidGas[grid];
    {refused[FluidGas[grid, 0]], refused[FluidGas[Grid2DPeriodic[{12, 16}, 8]]], refused[FluidBox[grid, 0, 5]], refused[FluidFlat[1, 0]], refused[gas["energy", IdentityMatrix[3]]], refused[gas["energy", one, IdentityMatrix[3]]],
     refused[gas["flux", one, {0}]], refused[gas["spectra_at", one, 0]], refused[gas["loop", 1, 0]], refused[gas["loop", 1, 1, "delay" -> -1]], refused[gas["loop", 1, 1]["look", IdentityMatrix[3]]], refused[gas["settle", one, one, 0]],
     refused[gas["imprint", one, {<|v, "x" -> 9|>}, 12]], refused[gas["imprint", one, {<|v, "sign" -> 3|>}, 12]], refused[gas["fastest_fading", 1, 0]], refused[Evolve2DSplitStep[grid, one, 1]["potential", IdentityMatrix[3]]]}],
  ConstantArray[True, 16], TestID -> "a fluid refuses wrong input"]

(* Units, errors and conventions. *)
VerificationTest[Module[{rb = UnitsRecoil[86.909180527, 2 Pi/0.780241209686, UnitsLabAtom], all},
    all = {UnitsSI, UnitsEVNMFS, UnitsAtomic, UnitsLabAtom, UnitsRelativistic["eV"], UnitsRelativistic["TeV"]};
    {And @@ Flatten[Table[near[UnitsConvert[1, q, s, s[q]], 1, 10^-11], {s, all}, {q, {"mass", "length", "time", "energy", "temperature"}}]],
     And @@ Flatten[Table[near[UnitsConvert[s[First[c]], c[[2]], s, Last[c]], 1, 10^-11], {s, Append[all, rb]},
       {c, {{"hbar", "action", "hbar"}, {"h", "action", "h"}, {"c", "velocity", "c"}, {"m_e", "mass", "m_e"}, {"m_u", "mass", "u"}, {"k_B", {1, 2, -2, -1}, "k_B"}}}]],
     near[UnitsConvert[1, "time", UnitsAtomic, "s"] 10^17, 2.4188843265864, 10^-12], near[UnitsConvert[1, "energy", rb, "h kHz"], 3.771, 10^-4], UnitsConvert[v, "length", "um", "nm"]}],
  {True, True, True, True, 1000 v}, TestID -> "units by their labels, their constants and published numbers"]
VerificationTest[Module[{small = UncertaintyPropagate[Exp, 0, 0.05], large, s = 0.8, root, cov, both},
    SeedRandom[1];
    large = UncertaintyPropagate[Exp, 0, s, "samples" -> 20000];
    root = UncertaintyPropagate[ScatterBarrier[#, 1]["T", 1] &, 1, 0.6, "method" -> "derivative"];
    cov = UncertaintyCovariance[{0.1, 0.2}, {{1, 0.5}, {0.5, 1}}];
    both = UncertaintyPropagate[{#1 + #2, #1 - #2} &, {1, 2}, cov];
    {small["method"], small["linear"], near[small["sigma"], 0.05, 10^-7], large["method"], large["linear"], Abs[large["sigma"] - Sqrt[Exp[s^2] (Exp[s^2] - 1)]] < 5 large["sigma_error"],
     near[large["low"], Exp[-s], 0.02], root["sigma_error"], root["linear"], near[both["covariance"], {{0.07, -0.03}, {-0.03, 0.03}}, 10^-13],
     near[UncertaintyPropagate[{#1 + #2, #1 - #2}/2 &, both["value"], both["covariance"]]["covariance"], cov, 10^-13]}],
  {"derivative", True, True, "sampling", False, True, True, Infinity, False, True, True}, TestID -> "errors through a calculation"]
VerificationTest[Module[{lifted, r = 1. - 10.^-12},
    SeedRandom[1];
    lifted = UncertaintyPropagate[10.^14 + #^2 &, 0, 1];
    {lifted["method"], lifted["linear"], near[lifted["sigma"], Sqrt[2.], 0.2],
     near[UncertaintyPropagate[Identity, 10^15, 1]["sigma"], 1, 10^-3], refused[UncertaintyPropagate[Identity, 10^16, 1]], UncertaintyPropagate[Sin[#]^2 + Cos[#]^2 &, 1, 0.3]["method"],
     near[#1, #2, 0.01] & @@ (Function[top, UncertaintyPropagate[top + #^2 &, 0, 1, "method" -> "sampling", "random" -> (0.5 &)]["sigma"]] /@ {10.^14, 0}), UncertaintyPropagate[10.^14 &, 0, 1][[{"method", "sigma"}]],
     near[UncertaintyPropagate[#1 - #2 &, {0, 0}, {{1, r}, {r, 1}}, "method" -> "derivative"]["sigma"], Sqrt[2 (1 - r)], 10^-3],
     UncertaintyPropagate[#1 - 3 #2 &, {0, 0}, {{9, 3}, {3, 1}}]["sigma"] < 10^-15}],
  {"sampling", False, True, True, True, "derivative", True, <|"method" -> "derivative", "sigma" -> 0.|>, True, True}, TestID -> "an offset hides no error, nor does a correlation that is almost perfect"]
VerificationTest[Module[{w = ConventionsInfiniteWell[s, "centred"]},
    {Table[Simplify[w["psi", n, x] - Sqrt[2/s] If[OddQ[n], Cos, Sin][n Pi x/s], s > 0 && -s/2 < x < s/2], {n, 4}], w["mean_x", 2], Simplify[w["x_matrix", 1, 2]],
     Simplify[Superpose[w, {1, 1}]["mean_x", 0]], Simplify[ConventionsConvert[a, "gaussian_width", "exponent", "sigma"], a > 0]}],
  {{0, 0, 0, 0}, 0, 16 s/(9 Pi^2), 16 s/(9 Pi^2), 1/(2 Sqrt[a])}, TestID -> "textbook conventions, as formulas"]
VerificationTest[{refused[UnitsConvert[1, "energy", UnitsNatural, "eV"]], refused[UnitsConvert[1, "length", "nm", "s"]], refused[UnitsConvert[1, "length", "furlong", "m"]], refused[UnitsConvert[1, "length", "m/", "m"]],
    refused[UnitsConvert[1, "length", "m^1.5", "m"]], refused[UnitsConvert[1, "size", "m", "m"]], refused[UnitsRelativistic["J"]], refused[UnitsScaled[0, 1]], refused[UncertaintyPropagate[Identity, 1, -1]],
    refused[UncertaintyPropagate[Identity, 1, 1, "method" -> "best"]], refused[UncertaintyPropagate[I &, 1, 1]], refused[UncertaintyPropagate[Plus, {1, 1}, {{1, 2}, {2, 1}}]], refused[UncertaintyPropagate[Identity, 1, 1, "samples" -> 5]],
    refused[UncertaintyCovariance[{1, 1}, {{2, 0}, {0, 1}}]], refused[ConventionsConvert[1, "size", "radius", "width"]], refused[ConventionsConvert[0, "decay", "population", "lifetime"]], refused[ConventionsFourier["mine"]],
    refused[ConventionsFourier["scale" -> 0]], refused[ConventionsFourier["factor" -> -1]], refused[ConventionsInfiniteWell[1, "left"]], refused[ConventionsFiniteWell[1, 1, "zero" -> "top"]]},
  ConstantArray[True, 21], TestID -> "units, errors and conventions refuse wrong input"]
VerificationTest[Module[{g = GridPeriodic[8, 8], still = ConstantArray[Sqrt[1/8.], 8], moving},
    moving = Exp[2. Pi I g["x"]/8]/Sqrt[8];
    {Max[Abs[FieldScalar[]["particle", still, g]["psi"]]] < 10^-14, Max[Abs[FieldScalar[]["particle", 0.6 still + 0.8 moving, g]["psi"] - 0.8 moving]] < 10^-14,
     Max[Abs[FieldScalar[1/1000]["particle", still, g]["psi"] - still]] < 10^-14}],
  {True, True, True}, TestID -> "a massless field has no particle at rest"]
VerificationTest[Module[{two = PerturbExpand[{{0, 0}, {0, 1}}, {{0, s}, {s, x}}, 1, 4]}, Simplify[two["energies"] - {0, 0, -s^2, s^2 x, s^4 - s^2 x^2}]], {0, 0, 0, 0, 0}, TestID -> "two levels in any order, with letters in the change"]
VerificationTest[Module[{pair = PerturbExpand[DiagonalMatrix[{1, 1, 2}], {{0, 1/5, 3/10}, {1/5, 0, 1/10}, {3/10, 1/10, 0}}, 1, 20], whole},
    whole = MatrixEigh[N[DiagonalMatrix[{1, 1, 2}] + {{0, 1/5, 3/10}, {1/5, 0, 1/10}, {3/10, 1/10, 0}}/4]];
    {pair["levels"], AllTrue[pair["h"], Simplify[# - ConjugateTranspose[#]] === {{0, 0}, {0, 0}} &], near[pair["at", 1/4]["values"], Take[whole["values"], 2], 10^-11]}],
  {{1, 2}, True, True}, TestID -> "equal levels are taken together"]
(* Exact eigenvectors come in any length, which must not matter. *)
VerificationTest[Module[{h0 = {{2, 1, 1}, {1, 2, 1}, {1, 1, 2}}, v = {{1, 2, 0}, {2, 0, I}, {0, -I, -1}}, u = MatrixEigh[{{2, 1, 1}, {1, 2, 1}, {1, 1, 2}}]["vectors"]},
    {Simplify[ConjugateTranspose[u] . u] === IdentityMatrix[3], Simplify[PerturbExpand[{{1, 1}, {1, 1}}, IdentityMatrix[2], 1]["energies"]],
     Table[near[N[PerturbExpand[h0, v, k, 4]["energies"]], PerturbExpand[N[h0], v, k, 4]["energies"], 10^-11], {k, {1, 3}}]}],
  {True, {0, 1, 0}, {True, True}}, TestID -> "an exact H0 that is not diagonal"]
VerificationTest[{refused[PerturbExpand[{{0, 0}, {0, 1}}, {{0, 1}, {1, 0}}, 3]], refused[PerturbExpand[{{0, 0}, {0, 1}}, {{0, 1}, {2, 0}}, 1]], refused[PerturbExpand[{{0, 0}, {0, 1}}, {{0, 1}, {1, 0}}, 1, 201]],
    refused[PerturbExpand[{{0, 0}, {0, 1}}, {{0, 1}, {1, 0}}, 1, "within" -> -1]], refused[PerturbMixing[{{1, 0}, {0, 1}}, {{0, 1}, {1, 0}}, 1]], refused[PerturbRadius[ConstantArray[1, 8]]]},
  ConstantArray[True, 6], TestID -> "perturbation theory refuses wrong input"]

VerificationTest[CondensateSlabMode[2, 2, 1, -1]["omega"], Sqrt[5]/2, TestID -> "unit planar coupling"]
VerificationTest[CondensateSlabMode[2, 2, 1, 1, "sine"]["mu"], 3/2, TestID -> "frozen hard-wall profile"]
VerificationTest[With[{q = FeedbackFilteredMoments[Sqrt[5]/2, 1/2, 3, 1/5]}, q["total"]/q["inferred"]], 8/5,
  TestID -> "filtered feedback energy including motion"]
VerificationTest[refused[FeedbackFilteredMoments[1, 0, 1, 1]], True, TestID -> "feedback loop needs positive gain"]
VerificationTest[With[{mode = CondensateSlabMode[1, 1.*^-200, 1, 1.*^-100, "periodic", 1.*^200]},
    Abs[mode["speed"]/1.*^-200 - 1] < 2*^-14 && Abs[mode["omega"]/1.*^-300 - 1] < 2*^-14],
  True, TestID -> "tiny speed and frequency at large mass"]
VerificationTest[With[{r = FeedbackFilteredMoments[1.*^-100, 1, 1, 2.*^-200, 1.*^200]},
    Abs[r["inferred"]/1.*^-200 - 1] < 2*^-14 && Abs[r["potential"]/5.*^-201 - 1] < 2*^-14],
  True, TestID -> "mass restores the scale of the potential energy"]
