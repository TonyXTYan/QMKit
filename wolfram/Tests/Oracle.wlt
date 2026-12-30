(* Every row of oracle/oracle.csv, which all the implementations have to reproduce. $root is the repository, which run.wls sets. *)

If[Not[StringQ[$root]], $root = FileNameDrop[$TestFileName, -3]; PacletDirectoryLoad[FileNameJoin[{$root, "wolfram"}]]];
Needs["QMKit`"];

(* The modules that the table covers and this package leaves out, on purpose. *)
leftOut = {};

(* No result may rest on Wolfram alone. Whatever the package can be asked is compared here with numbers that something else worked out: those of
   the table, which come from mpmath, or those of the Python version in python.json. What neither reaches has to stand in this list, and in
   README.md, as {symbol, name}. *)
onlyWolfram = {};

(* So the calls are noted as they come from outside the package: {symbol} for a function or a constructor, {symbol, name} for a member. *)
asked = {}; settings = <||>; held = <||>;
SetAttributes[note, HoldAll];
note[QMKit`Private`ask[symbol_, data_, name_, _]] := (held[symbol] = Keys[data]; AppendTo[asked, {symbol, name}]);
note[body_] := AppendTo[asked, FirstCase[Hold[body], HoldPattern[QMKit`Private`bind[symbol_, ___]] :> {symbol}, {}, Infinity]];
QMKit`Private`bind[symbol_Symbol, spec_, _] /; (settings[symbol] = Replace[spec, (name_ -> _) :> name, {1}]; False) := Null;
QMKit`Private`guard[body_] /; (If[Not[QMKit`Private`$inside], note[body]]; False) := Null;

number[text_String] := Block[{stream = StringToStream[text]}, With[{value = Read[stream, Number]}, Close[stream]; N[value]]]
rows = Function[{id, func, params, expected, rtol, atol},
    <|"id" -> id, "func" -> func, "p" -> ImportString[params, "RawJSON"], "expected" -> number[expected], "rtol" -> number[rtol], "atol" -> number[atol]|>] @@@
  Rest[Import[FileNameJoin[{$root, "oracle", "oracle.csv"}], "CSV", "Numeric" -> False]];

(* An object or a call with those of its settings that the row gives. *)
with[f_, p_, names_, more_: {}] := f @@ Join[Normal[KeyTake[p, names]], more]
part[name_, z_] := If[StringEndsQ[name, "_re"], Re[z], Im[z]]
letter[x_, list_] := list[[x /. {"x" -> 1, "y" -> 2, "z" -> 3}]]
masses = {"m", "hbar"};

system[name_] := name /. {"SI" -> UnitsSI, "EV_NM_FS" -> UnitsEVNMFS, "ATOMIC" -> UnitsAtomic, "LAB_ATOM" -> UnitsLabAtom}
system[{"relativistic", energy_}] := UnitsRelativistic[energy]
system[{"recoil", m_, k_, base_}] := UnitsRecoil[m, k, system[base]]
system[{"scaled", m_, length_, base_}] := UnitsScaled[m, length, system[base]]
value["units", "convert", p_] := UnitsConvert[p["value"], p["quantity"], system[p["from"]], system[p["to"]]]
value["units", name_, p_] := StringSplit[name, "."] /. {of_, field_} :> system[of][field]
well[f_, names_][name_, p_] := With[{w = with[f, p, Join[names, masses]]}, Switch[name,
  "count", w["count"], "uncertainty", w["sigma_x", p["n"]] w["sigma_p", p["n"]],
  _, w[name, Sequence @@ Lookup[p, Select[{"n", "i", "j", "x"}, KeyExistsQ[p, #] &]]]]]
value["infinite", name_, p_] := well[WellsInfinite, {"L"}][name, p]
value["finite", name_, p_] := well[WellsFinite, {"V0", "a"}][name, p]
value["harmonic", name_, p_] := well[WellsHarmonic, {"omega"}][name, p]
value["barrier", name_, p_] := with[ScatterBarrier, p, {"V0", "a", "m", "hbar"}][name, p["E"]]
value["well", name_, p_] := with[ScatterWell, p, {"V0", "a", "m", "hbar"}][name, p["E"]]
value["step", name_, p_] := with[ScatterStep, p, {"V0", "m", "hbar"}][name, p["E"]]
value["piecewise", name_, p_] := with[ScatterPiecewise, p, {"edges", "V", "m", "hbar"}]["solve", p["E"]][name]
value["gaussian", name_, p_] := With[{g = with[PacketsFreeGaussian, p, {"sigma0", "x0", "k0", "m", "hbar"}]}, Which[
  MemberQ[{"sigma", "mean_x"}, name], g[name, p["t"]], StringStartsQ[name, "psi"], part[name, g["psi", p["x"], p["t"]]], True, part[name, g["phi", p["k"], Lookup[p, "t", 0]]]]]
value["box", name_, p_] := If[name === "phi", FourierBox[p["a"]]["phi", p["k"]], FourierBox[p["a"]]["series_coeff", p["n"], p["L"]]]
value["superpose" | "superpose_harmonic", name_, p_] := With[
  {s = Superpose[If[KeyExistsQ[p, "L"], with[WellsInfinite, p, {"L", "m", "hbar"}], with[WellsHarmonic, p, {"omega", "m", "hbar"}]], p["coeffs"]]},
  Switch[name, "mean_x", s[name, p["t"]], "beat_period", s[name, p["i"], p["j"]], "psi_map_re" | "psi_map_im", part[name, Extract[s["psi_map", p["x"], p["t"]], p["at"] + 1]], _, s[name]]]
value["solve1d", name_, p_] := With[{grid = GridDirichlet[Length[p["V"]], p["x_min"], p["x_max"]]}, If[name === "shoot",
  with[Solve1DShoot, p, {"V", "E", "m", "hbar"}, {"grid" -> grid}]["mismatch"],
  with[Solve1DEigen, p, {"V", "m", "hbar"}, {"grid" -> grid, "count" -> p["level"] + 1}]["energies"][[p["level"] + 1]]]]
value["solve2d", name_, p_] := with[Solve2DEigen, p, {"V", "region", "m", "hbar"},
  {"grid" -> Grid2DPeriodic[Dimensions[p["V"]], p["length"]], "count" -> p["level"] + 1}]["energies"][[p["level"] + 1]]
value["evolve1d", name_, p_] := part[name, with[Evolve1DSplitStep, p, {"V", "dt", "m", "hbar", "g"}, {"grid" -> GridPeriodic[Length[p["V"]], p["length"]]}][
  "step", p["start"], p["steps"]][[p["at"] + 1]]]
value["evolve2d", "flux_tube", p_] := Extract[letter[p["axis"],
  with[Evolve2DFluxTube, p, {"flux", "radius", "center", "hbar"}, {"grid" -> Grid2DPeriodic[p["n"], p["length"]]}]], p["at"] + 1]
value["evolve2d", name_, p_] := part[name, Extract[with[Evolve2DSplitStep, p, {"V", "dt", "m", "hbar", "A", "g"},
  {"grid" -> Grid2DPeriodic[Dimensions[p["V"]], p["length"]]}]["step", p["start"], p["steps"]], p["at"] + 1]]
value["phase_space", "wigner", p_] := With[{grid = GridPeriodic[p["n"], p["length"]]},
  PhaseSpaceWigner[with[PacketsFreeGaussian, p, {"sigma0", "x0", "k0"}]["psi", grid["x"]], grid, {p["p"]}, p["hbar"]][[p["at"] + 1, 1]]]
value["cat", name_, p_] := with[PhaseSpaceCat, p, {"phase", "kappa", "omega", "m", "hbar"}, {"alpha" -> p["alpha"] . {1, I}}][
  name, Sequence @@ Lookup[p, Select[{"x", "p"}, KeyExistsQ[p, #] &]], p["t"]]
value["hydrogen", name_, p_] := Which[
  StringEndsQ[name, "_matrix"], letter[StringTake[name, 1], with[Hydrogen, p, {"Z", "m", "k", "hbar"}]["position_matrix", p["s1"], p["s2"]]],
  name === "polar", Hydrogen[]["polar", p["l"], p["m"], p["u"]],
  True, with[Hydrogen, p, {"Z", "m", "k", "hbar"}][name, Sequence @@ Lookup[p, Select[{"n", "l", "r"}, KeyExistsQ[p, #] &]]]]
value["qubit", "rotate", p_] := letter[p["axis"], with[QubitRotate, p, {"v", "omega", "delta", "phase", "t"}]]
value["qubit", "rabi", p_] := with[QubitRabi, p, {"omega", "delta", "t"}]
value["qubit", "ramsey", p_] := with[QubitRamsey, p, {"omega", "delta", "wait"}]
value["bell", "pp", p_] := with[BellProbabilities, p, {"a", "b", "visibility"}]["pp"]
value["bell", "local_correlation", p_] := with[BellLocalCorrelation, p, {"a", "b"}]
value["eraser", name_, p_] := with[EraserSlits, p, {"separation", "width", "wavelength", "distance"}]["joint",
  Sequence @@ Normal[KeyTake[p, {"x", "theta", "phase", "coherence"}]]][name]
value["ghost", name_, p_] := with[p["kind"] /. {"entangled" -> GhostEntangled, "classical" -> GhostClassical, "thermal" -> GhostThermal}, p, {"delta", "spread"}][
  name, Sequence @@ Normal[KeyTake[p, {"plane", "first", "second", "rects", "x", "y"}]]]
value["paths", name_, p_] := part[name, Which[
  StringStartsQ[name, "kernel"], with[PathsFree, p, {"t", "m", "hbar"}]["kernel", p["a"], p["b"]],
  StringStartsQ[name, "mean_arrow"], PathsMeanArrow[p["kinks"], p["spread"]],
  True, with[PathsKinked, p, {"t1", "t2", "m", "hbar"}]["opening", p["a"], p["b"], p["y0"], p["y1"]]]]
value["hom", "classical", p_] := with[HomClassical, p, {"overlap", "reflectivity"}]
value["hom", name_, p_] := With[{v = with[HomOverlap, p, {"delay", "sigma", "detuning", "angle", "purity"}]},
  If[name === "overlap", v, with[HomProbabilities, p, {"reflectivity", "statistics"}, {"overlap" -> v}][name]]]
value["frames", name_, p_] := With[{seen = FramesChange[p["re"] + I p["im"]]}, If[name === "purity", FramesPurity[seen], Re[Extract[seen, p["at"] + 1]]]]
value["lattice", name_, p_] := with[LatticeOptical, p, {"depth", "d", "m", "hbar"}][name, Sequence @@ Lookup[p, Select[{"k", "band", "force"}, KeyExistsQ[p, #] &]]]
value["grover", name_, p_] := With[{s = with[GroverSearch, p, {"items", "marked"}]}, Switch[name,
  "success", s[name, p["steps"]], "classical", s[name, p["looks"]], _, part[name, s["amplitudes", p["steps"]][StringDrop[name, -3]]]]]
value["shor", "chance", p_] := with[ShorChance, p, {"base", "modulus", "qubits"}]
value["shor", name_, p_] := With[{r = with[ShorRegister, p, {"period", "qubits"}]},
  If[name === "probability", r[name, p["reading"]], part[name, r["amplitude", p["reading"], p["offset"], p["teeth"]]]]]
value["ions", name_, p_] := With[{g = with[IonsGate, p, {"coupling", "detuning", "nbar"}]}, Which[
  StringStartsQ[name, "displacement"], part[name, g["displacement", p["t"]]], MemberQ[{"fidelity", "phase"}, name], g[name, p["t"]],
  True, g["populations", p["t"]][name]]]
value["zeno", "driven", p_] := ZenoDriven[p["n"], p["angle"]]
value["zeno", "population", p_] := ZenoPopulation[p["n"], p["angle"]]
value["zeno", "watched", p_] := with[ZenoDecay, p, {"rate", "width", "detuning"}]["watched", p["t"], p["n"]]
value["zeno", name_, p_] := part[name, with[ZenoDecay, p, {"rate", "width", "detuning"}]["amplitude", p["t"]]]
value["hbt", "filling", p_] := with[HbtFilling, p, {"density", "axes"}, {"length" -> with[HbtLength, p, {"size", "t", "m", "hbar"}]}]
value["hbt", "g2", p_] := with[HbtG2, p, {"distance", "statistics", "blur", "axes"}, {"length" -> with[HbtLength, p, {"size", "t", "m", "hbar"}]}]
value["spin", "rotation", p_] := Extract[SpinRotation[p["j"], p["angle"]], p["at"] + 1]
value["spin", name : "matrices_re" | "matrices_im", p_] := part[name, Extract[SpinMatrices[p["j"]][p["axis"]], p["at"] + 1]]
value["spin", "kernel", p_] := SpinKernel[p["j"], Lookup[p, "s", 0]][[p["at"] + 1]]
spun[p_] := SpinEvolve[SpinRotation[p["n"]/2, Pi/2.][[All, 1]], p["t"], p["field"], p["twist"]]
value["spin", "evolve_re", p_] := Re[spun[p][[p["at"] + 1]]]
value["spin", "evolve_im", p_] := Im[spun[p][[p["at"] + 1]]]
value["spin", name_ /; StringStartsQ[name, "moments."], p_] := Extract[SpinMoments[spun[p]][StringDrop[name, 8]], p["at"] + 1]
value["spin", name_ /; StringStartsQ[name, "squeezing."], p_] := SpinSqueezing[spun[p]][StringDrop[name, 10]]
value["spin", name_, p_] := SpinTwist[p["n"], p["angle"]][StringDrop[name, 6]]
value["teleport", "swap", p_] := letter[p["axis"], TeleportSwap[p["first"], p["second"]][[p["answer"] + 1]]]
value["teleport", "intact", p_] := TeleportIntact[p["quality"], p["qubits"]]
value["teleport", "register", p_] := With[{there = TeleportRegister[p["re"] + I p["im"], p["answers"]]},
  If[p["part"] === "re", Re, Im][there[[p["at"][[1]] + 1]] Conjugate[there[[p["at"][[2]] + 1]]]]]
value["teleport", "arrow", p_] := letter[p["axis"], TeleportArrows[p["v"], p["quality"]][[p["answer"] + 1]]]
value["condensate", "slab_mode", p_] := with[CondensateSlabMode, p, {"height", "coupling", "density", "k", "profile", "m", "hbar"}][p["of"]]
value["condensate", "polylog", p_] := CondensatePolylog[p["order"], p["z"]]
value["condensate", name_, p_] := With[{trap = with[CondensateTrap, p, {"atoms", "axial", "radial", "a", "m", "hbar"}]}, Switch[name,
  "scales", trap[name, p["flight"]][[p["along"] /. {"axial" -> 1, "radial" -> 2}]],
  "fraction", trap[name, p["t"]], _, trap["column", p["x"], p["y"], p["t"]][name]]]
value["fermi", "integral", p_] := FermiIntegral[p["order"], p["u"]]
value["fermi", name_, p_] := With[{trap = with[FermiTrap, p, {"atoms", "axial", "radial", "m", "hbar"}]}, Switch[name,
  "occupation", trap[name, p["E"], p["t"]], "cloud", First[trap[name, p["t"], p["flight"]]], "column", trap[name, p["x"], p["y"], p["t"]], _, trap[name, p["t"]]]]
value["bragg", name_, p_] := Module[{out = with[BraggPulse, p, {"order", "rabi", "width", "shape", "zeros", "tones"}, {"step" -> 0.005}]["amplitudes", p["offset"]], at},
  at[order_] := Extract[out["psi"], FirstPosition[out["orders"], order]];
  If[name === "share", Abs[at[p["m"]]]^2, Arg[at[p["order"]]/at[-p["order"]]]]]

(* Small systems. Parts of a system and jumps count from 0 in the table and from 1 here. *)
table[m_] := m["re"] + I m["im"]
vector[rows_] := rows . {1, I}
value["matrix", name : "evolve_re" | "evolve_im", p_] := part[name, MatrixEvolve[table[p["H"]], vector[p["psi"]], p["t"], p["hbar"]][[p["at"] + 1]]]
value["matrix", name_, p_] := With[{out = MatrixEigh[table[p["H"]]]},
  If[name === "eigh.value", out["values"][[p["level"] + 1]], part[name, out["vectors"][[p["at"] + 1, p["level"] + 1]]]]]
value["density", name_, p_] := Which[
  StringStartsQ[name, "reduce"], part[name, Extract[DensityReduce[vector[p["psi"]], p["dims"], p["keep"] + 1], p["at"] + 1]],
  name === "concurrence", DensityConcurrence[vector[p["psi"]]],
  name === "purity", DensityPurity[table[p["rho"]]], True, DensityEntropy[table[p["rho"]], p["base"]]]
value["lindblad", name_, p_] := With[{h = table[p["H"]], jumps = table /@ p["jumps"]}, Which[
  StringStartsQ[name, "evolve"], part[name, Extract[First[LindbladEvolve[h, jumps, table[p["rho"]], {p["t"]}, p["hbar"]]], p["at"] + 1]],
  StringStartsQ[name, "steady"], part[name, Extract[LindbladSteady[h, jumps, p["hbar"]], p["at"] + 1]],
  StringStartsQ[name, "monitor"], With[{out = LindbladMonitor[h, jumps, p["dt"], p["efficiency"], table /@ p["drives"], p["hbar"]]["step",
      If[KeyExistsQ[p, "psi"], vector[p["psi"]], table[p["rho"]]], p["noise"], p["drive"]]},
    If[name === "monitor.record", out["record"][[p["at"] + 1]], part[name, Extract[If[VectorQ[out["state"]], DensityPure[out["state"]], out["state"]], p["at"] + 1]]]],
  True, Module[{k = 0, draws = p["draws"], click},
    click = LindbladTrajectory[h, jumps, vector[p["psi"]], {8}, (k++; If[k <= Length[draws], draws[[k]], 0]) &]["clicks"][[p["click"] + 1]];
    If[name === "click.t", click["t"], click["jump"] - 1]]]]
gasOf[p_] := with[FluidGas, p, {"g", "density", "m", "hbar"}, {"grid" -> Grid2DPeriodic[If[KeyExistsQ[p, "psi"], Dimensions[p["psi", "re"]], {8, 4}], p["length"]]}]
insideOf[p_] := Lookup[p, "inside", None] /. Null -> None
waveOf[p_] := p["psi", "re"] + I p["psi", "im"]
value["fluid", name_ /; StringStartsQ[name, "vortex_pair."], p_] := FluidVortexPair[p["x1"], p["y1"], p["x2"], p["y2"], p["circulation"], p["t"]][StringDrop[name, 12]]
value["fluid", name_ /; StringStartsQ[name, "damped_mode."], p_] := FluidDampedMode[p["omega"], p["rate"], p["q"], p["p"], p["dt"], p["steps"]][StringDrop[name, 12]]
value["fluid", name_ /; StringStartsQ[name, "flat"], p_] := with[FluidFlat, p, {"a", "omega", "m", "hbar"}][StringDrop[name, 5]]
value["fluid", name_ /; StringStartsQ[name, "worldlines."], p_] := With[{lines = FluidWorldlines[p["phases"], p["shape"], p["periodic"]]},
  Switch[name, "worldlines.points", Total[Length /@ lines["paths"]],
    "worldlines.dt", Total[(Last[#][[3]] - First[#][[3]]) & /@ lines["paths"]],
    _, Length[lines[StringDrop[name, 11]]]]]
value["fluid", name_ /; StringStartsQ[name, "next_gap."], p_] := FluidNextGap[p["short"], p["long"], p["prefer_long"]][Last[StringSplit[name, "."]]]
value["fluid", name_ /; StringStartsQ[name, "link." | "nearest."], p_] := With[{rule = If[StringStartsQ[name, "link."], FluidLink, FluidNearest]},
  With[{links = rule[p["before"], p["after"], p["reach"], p["period"]]["links"], field = Last[StringSplit[name, "."]]},
    If[field == "count", Length[links], First[links][field]]]]
value["fluid", "box", p_] := Extract[FluidBox[Grid2DPeriodic[p["n"], p["length"]], p["side"], p["height"], p["edge"]], p["at"] + 1]
value["fluid", name_ /; StringStartsQ[name, "spectra_at"], p_] := First[gasOf[p]["spectra_at", waveOf[p], p["k"], insideOf[p]][StringDrop[name, 11]]]
value["fluid", name_ /; StringStartsQ[name, "spectra."], p_] := gasOf[p]["spectra", waveOf[p], insideOf[p]][StringDrop[name, 8]][[p["ring"] + 1]]
value["fluid", name_ /; StringStartsQ[name, "flux"], p_] := First[gasOf[p]["flux", waveOf[p], {p["scale"]}, p["V"], p["loop"]][StringDrop[name, 5]]]
value["fluid", "vortices.count", p_] := Length[gasOf[p]["vortices", waveOf[p]]]
value["fluid", name_ /; StringStartsQ[name, "vortices"], p_] := gasOf[p]["vortices", waveOf[p]][[p["at"] + 1]][StringDrop[name, 9]]
value["fluid", "frequency", p_] := gasOf[p]["frequency", p["k"]]
value["fluid", name_ /; StringStartsQ[name, "bogoliubov."], p_] := gasOf[p]["bogoliubov", p["k"]][StringDrop[name, 11]]
value["fluid", "fastest_fading", p_] := gasOf[p]["fastest_fading", p["k"], p["time"]]
value["fluid", "energy", p_] := gasOf[p]["energy", waveOf[p], Lookup[p, "V", None]]
value["fluid", name_ /; StringStartsQ[name, "motion."], p_] := gasOf[p]["motion", waveOf[p]][StringDrop[name, 7]]
value["fluid", name_ /; StringStartsQ[name, "imprint"], p_] := part[name, Extract[gasOf[p]["imprint", waveOf[p], p["vortices"], p["side"]], p["at"] + 1]]
value["fluid", name_ /; StringStartsQ[name, "settle"], p_] := part[name, Extract[gasOf[p]["settle", waveOf[p], p["V"], p["time"]], p["at"] + 1]]
value["fluid", "loop", p_] := Module[{watch = gasOf[p]["loop", p["rate"] Exp[-#^2] &, p["time"], p["most"]], density = Abs[waveOf[p]]^2, none},
  {none, watch} = watch["look", density];
  If[Max[Abs[none]] > 0, $Failed, Extract[First[watch["look", density + p["change"]]], p["at"] + 1]]]
value["fluid", name_, p_] := gasOf[p][name]

watched[p_] := with[FeedbackOscillator, p, {"strength", "efficiency", "heating", "omega", "m", "hbar"}]
value["feedback", "filtered_moments", p_] := with[FeedbackFilteredMoments, p, {"omega", "gain", "bandwidth", "noise", "m"}][p["of"]]
value["feedback", name_ /; StringStartsQ[name, "step"], p_] := With[{out = watched[p]["stepper", p["dt"]]["step", AssociationThread[{"x", "p", "xx", "pp", "xp"}, p["state"]], p["noise"], p["force"]]},
  If[name === "step.record", out["record"], out["state"][p["of"]]]]
value["feedback", name_, p_] := With[{v = If[StringStartsQ[name, "control"], watched[p]["control", p["gain"], p["stiffness"] /. Null -> Automatic][StringDrop[name, 8]], watched[p][name]]},
  If[KeyExistsQ[p, "of"], v[p["of"]], v]]
value["field", name_, p_] := Module[{f = with[FieldScalar, p, {"mass", "c", "hbar"}], what = StringSplit[name, "."], given, out},
  If[name === "gap", Return[f["gap"], Module]];
  If[KeyExistsQ[p, "k"], Return[f[name, p["k"]], Module]];
  given = Join[Lookup[p, Select[{"phi", "pi", "normals"}, KeyExistsQ[p, #] &]], If[KeyExistsQ[p, "psi"], {vector[p["psi"]]}, {}], {GridPeriodic[p["n"], p["length"], p["center"]]}, If[KeyExistsQ[p, "t"], {p["t"]}, {}]];
  out = f[First[what], Sequence @@ given];
  Which[Not[KeyExistsQ[p, "at"]], out, Length[what] == 1, out[[p["at"] + 1]], StringStartsQ[Last[what], "psi"], part[name, out["psi"][[p["at"] + 1]]], True, out[Last[what]][[p["at"] + 1]]]]
value["fock", name_ /; StringStartsQ[name, "beat_weight."], p_] := FockBeatWeight[p["mean_a"], p["mean_b"], p["joint"]][StringDrop[name, 12]]
value["fock", "poisson", p_] := FockPoisson[p["mean"], p["n"]]
value["fock", name_, p_] := With[{out = If[StringStartsQ[name, "coherent"], FockCoherent[vector[p["alpha"]], p["size"]],
    FockBeamSplitter[vector[p["psi"]], p["sizes"], p["theta"], p["phase"]]]},
  If[StringEndsQ[name, "lost"], out["lost"], part[name, If[ListQ[p["at"]], Extract[Partition[out["psi"], p["sizes"][[2]]], p["at"] + 1], out["psi"][[p["at"] + 1]]]]]]
value["cavity", name_, p_] := With[{atom = CavityJaynesCummings[p["g"], p["delta"], p["hbar"]]},
  If[name === "level", atom["levels", p["n"]][[p["upper"] + 1]], atom["excited", FockCoherent[p["alpha"], p["size"]]["psi"], p["t"]]]]
value["cooling", name_, p_] := If[StringStartsQ[name, "coldest"], with[CoolingColdest, p, {"saturation", "gamma", "hbar"}, {}][StringDrop[name, 8]],
  With[{trap = with[CoolingTrap, p, {"detuning", "saturation", "gradient", "waist", "moment", "gamma", "k", "hbar"}, {}]},
    Switch[name, "rates", trap["rates", p["position"], p["velocity"]][[p["beam"] + 1]], "force", trap["force", p["position"], p["velocity"]][[p["axis"] + 1]], _, trap[name]]]]
value["condensate1d", name_, p_] := With[{out = with[Solve1DCondensate, p, {"V", "g", "m", "hbar"}, {"grid" -> GridPeriodic[Length[p["V"]], p["length"]]}][name]},
  If[name === "psi", out[[p["at"] + 1]], out]]
value["coupled1d", name_, p_] := part[name, with[Evolve1DCoupled, p, {"V", "dt", "g", "m", "hbar"}, {"grid" -> GridPeriodic[Length[First[p["start"]]], p["length"]]}][
  "step", p["start"], p["steps"]][[p["level"] + 1, p["at"] + 1]]]
matrixOf[terms_][x_] := Total[MapIndexed[If[#2 === {1}, 1, x^(First[#2] - 1)] table[#1] &, terms]]
value["levels", name : "evolve_re" | "evolve_im", p_] := part[name, LevelsEvolve[matrixOf[p["terms"]], vector[p["psi"]], {p["t"]}, "hbar" -> p["hbar"]][[1, p["at"] + 1]]]
value["levels", name_, p_] := With[{out = LevelsFollow[matrixOf[p["terms"]], p["values"]]}, If[name === "follow.value",
  out["values"][[p["place"] + 1, p["line"] + 1]], out["vectors"][[p["place"] + 1, p["at"] + 1, p["line"] + 1]]]]
perturbed[p_] := PerturbExpand[table[p["H0"]], table[p["V"]], p["level"] + 1, p["order"], Lookup[p, "within", 0]]
value["perturb", "mixing.part", p_] := PerturbMixing[table[p["H0"]], table[p["V"]], p["level"] + 1]["parts"][[p["at"] + 1]]
value["perturb", "mixing.weight", p_] := Abs[PerturbMixing[table[p["H0"]], table[p["V"]], p["level"] + 1]["amplitudes"][[p["at"] + 1]]]^2
value["perturb", "expand.energy", p_] := perturbed[p]["energies"][[p["k"] + 1]]
value["perturb", "at.value", p_] := perturbed[p]["at", p["strength"], p["upto"]]["values"][[p["line"] + 1]]
value["perturb", "at.weight", p_] := Abs[perturbed[p]["at", p["strength"], p["upto"]]["vectors"][[p["row"] + 1, p["line"] + 1]]]^2
value["perturb", name_ /; StringStartsQ[name, "radius"], p_] := PerturbRadius[perturbed[p]["energies"]][StringDrop[name, 7]]
value["perturb", name_, p_] := part[name, Extract[perturbed[p][StringTake[name, {8, -4}]][[p["k"] + 1]], p["at"] + 1]]
value["hubbard", "lobe", p_] := HubbardLobe[p["mu"], p["filling"]]
value["hubbard", name_, p_] := With[{chain = with[HubbardChain, p, {"atoms", "sites", "J", "U", "ring", "hbar"}]}, Switch[name,
  "energy", chain["ground"]["energy"],
  "ground", chain["ground"]["psi"][[p["at"] + 1]],
  "variance", chain["variance", chain["ground"]["psi"]][[p["site"] + 1]],
  "coherence", Extract[chain["coherence", chain["ground"]["psi"]], p["at"] + 1],
  "momentum", chain["momentum", chain["ground"]["psi"], p["k"]],
  _, With[{psi = chain["evolve", UnitVector[Length[chain["states"]], 1], p["t"]]},
    If[name === "numbers", chain["numbers", psi][[p["site"] + 1]], part[name, psi[[p["at"] + 1]]]]]]]

(* What goes around a formula: units, errors and conventions. *)
known = <|"well" -> (WellsInfinite[#1, #2]["energy", 1] &), "tunnel" -> (ScatterBarrier[#1, #2]["T", 1] &), "sum" -> (#1 + 2 #2 &), "product" -> Times, "cubic" -> (#1^3 + #2^2 &)|>;
value["uncertainty", name_, p_] := Module[{k = 0, c = p["correlation"], got},
  got = UncertaintyPropagate[known[p["f"]], p["values"], If[c == 0, p["errors"], UncertaintyCovariance[p["errors"], {{1, c}, {c, 1}}]],
    Sequence @@ Normal[KeyTake[p, {"method", "samples"}]], "random" -> (p["draws"][[++k]] &)][name];
  If[KeyExistsQ[p, "at"], got[[p["at"] + 1]], got]]
value["conventions", "convert", p_] := ConventionsConvert[p["value"], p["quantity"], p["from"], p["to"]]
value["conventions", name : "fourier_re" | "fourier_im", p_] := With[{f = with[ConventionsFourier, p, {"name", "sign", "hbar"}]}, With[{k = f["to_core", p["q"], 0]["k"]},
  part[name, f["from_core", k, with[PacketsFreeGaussian, p, {"sigma0", "x0", "k0"}]["phi", k]]["phi"]]]]
value["conventions", name_, p_] := With[{names = StringSplit[name, "."]},
  with[If[First[names] === "infinite", ConventionsInfiniteWell, ConventionsFiniteWell], p, {"V0", "size", "layout", "zero", "m", "hbar"}][
    Last[names], Sequence @@ Lookup[p, Select[{"n", "i", "j", "x"}, KeyExistsQ[p, #] &]]]]

(* A row's miss as a share of what it may be, and the rows whose miss is too large or no number at all. *)
miss[row_] := With[{got = value[Sequence @@ StringSplit[row["func"], ".", 2], row["p"]]}, If[NumericQ[got],
  Abs[N[got - row["expected"]]] - row["atol"] - row["rtol"] Abs[row["expected"]], got]]
misses[some_] := Select[some, Not[TrueQ[miss[#] <= 0]] &]

VerificationTest[Length[rows] > 500, True, TestID -> "the reference table is there"]
KeyValueMap[
  Function[{family, some}, If[Not[MemberQ[leftOut, family]],
    VerificationTest[#["id"] & /@ misses[some], {}, TestID -> "reference values: " <> family <> ", " <> ToString[Length[some]]]]],
  GroupBy[rows, First[StringSplit[#["func"], "."]] &]]

(* The same rows with exact numbers put in, for the formulas themselves. Numerical methods answer with machine numbers here too. *)
exactly[row_] := Append[row, "p" -> (row["p"] /. x_Real :> Rationalize[x, 0])]
byFormula = Select[rows, MemberQ[{"infinite", "harmonic", "barrier", "well", "step", "gaussian", "box", "superpose", "superpose_harmonic", "cat", "hydrogen", "qubit", "bell",
  "eraser", "ghost", "paths", "hom", "frames", "grover", "ions", "zeno", "hbt", "spin", "teleport"}, First[StringSplit[#["func"], "."]]] &&
  Not[KeyExistsQ[#["p"], "field"]] &];                              (* a spin in a field is stepped in time, so it is numerical *)
VerificationTest[{#["id"] & /@ misses[exactly /@ byFormula], Precision[value[Sequence @@ StringSplit[#["func"], ".", 2], exactly[#]["p"]]] & /@ byFormula // Union},
  {{}, {Infinity}}, TestID -> "reference values from exact input: " <> ToString[Length[byFormula]]]

(* Python's values: the call with exact numbers put in at the start, and the formula with them put in at the end. *)
calls = Import[FileNameJoin[{$root, "wolfram", "Tests", "python.json"}], "RawJSON"];
far[got_, call_] := With[{all = Flatten[{N[got, 20]}], want = call["expected"] . {1, I}},
  If[Length[all] === Length[want] && VectorQ[all, NumericQ], Max[Abs[all - want] - call["tol"] (1 + Abs[want])], got]]
early[call_] := ReleaseHold[ToExpression[call["call"], InputForm, Hold] /. given[call]]
given[call_] := Normal[KeyMap[ToExpression, ToExpression /@ call["with"]]]
late[call_] := ToExpression[call["call"]] /. given[call]
VerificationTest[Select[calls, Not[TrueQ[far[early[#], #] <= 0]] &][[All, "call"]], {}, TestID -> "Python's values: " <> ToString[Length[calls]]]
VerificationTest[Select[calls, #["with"] =!= <||> && Not[TrueQ[far[late[#], #] <= 0]] &][[All, "call"]], {}, TestID -> "Python's values, with symbols"]

(* Everything that can be asked: every function, every member, and what an object works out when it is made, except for its workings and for
   what is there only to refuse. *)
workings = {"n_min", "kind", "cross", "smooth", "half", "kinetic", "q", "starts", "edges", "gx", "gy", "position", "momentum",
  "whole", "bound_states", "waves", "slopes", "k2", "last", "waiting", "gain", "gen", "levels", "place", "H", "g", "flips"};
refusals = {GridDirichlet, #} & /@ {"to_k", "from_k", "moments_k"};
objects = DownValues[QMKit`Private`members][[All, 1, 1, 1]] // Cases[_Symbol?(Context[#] === "QMKit`" &)];
everything = Join[List /@ Keys[settings] // Select[Not[MemberQ[objects, First[#]]] &],
  Join @@ Table[{object, #} & /@ Join[Keys[QMKit`Private`members[object]], Complement[Lookup[held, object, {}], Lookup[settings, object, {}], workings]], {object, objects}]];
functions = Select[Names["QMKit`*"], StringContainsQ[ToString[ToExpression["QMKit`" <> # <> "::usage"]], "["] && Not[AssociationQ[ToExpression["QMKit`" <> #]]] &];
VerificationTest[{Complement[functions, SymbolName /@ Keys[settings]], Complement[everything, asked, refusals, onlyWolfram]}, {{}, {}}, TestID -> "nothing rests on Wolfram alone"]
