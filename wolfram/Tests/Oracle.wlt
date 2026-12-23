(* Every row of oracle/oracle.csv, which all the implementations have to reproduce. $root is the repository, which run.wls sets. *)

If[Not[StringQ[$root]], $root = FileNameDrop[ExpandFileName[$InputFileName], -3]; PacletDirectoryLoad[FileNameJoin[{$root, "wolfram"}]]];
Needs["QMKit`"];

(* The modules that the table covers and this package leaves out, on purpose. *)
leftOut = {};

number[text_String] := Block[{stream = StringToStream[text]}, With[{value = Read[stream, Number]}, Close[stream]; N[value]]]
rows = Function[{id, func, params, expected, rtol, atol},
    <|"id" -> id, "func" -> func, "p" -> ImportString[params, "RawJSON"], "expected" -> number[expected], "rtol" -> number[rtol], "atol" -> number[atol]|>] @@@
  Rest[Import[FileNameJoin[{$root, "oracle", "oracle.csv"}], "CSV", "Numeric" -> False]];

(* An object or a call with those of its settings that the row gives. *)
with[f_, p_, names_, more_: {}] := f @@ Join[Normal[KeyTake[p, names]], more]
part[name_, z_] := If[StringEndsQ[name, "_re"], Re[z], Im[z]]
letter[x_, list_] := list[[x /. {"x" -> 1, "y" -> 2, "z" -> 3}]]
masses = {"m", "hbar"};

value["units", name_, p_] := StringSplit[name, "."] /. {system_, field_} :> (system /. {"SI" -> UnitsSI, "EV_NM_FS" -> UnitsEVNMFS})[field]
well[f_, names_][name_, p_] := With[{w = with[f, p, Join[names, masses]]}, Switch[name,
  "count", w["count"], "uncertainty", w["sigma_x", p["n"]] w["sigma_p", p["n"]],
  _, w[name, Sequence @@ Lookup[p, Select[{"n", "i", "j", "x"}, KeyExistsQ[p, #] &]]]]]
value["infinite", name_, p_] := well[WellsInfinite, {"L"}][name, p]
value["finite", name_, p_] := well[WellsFinite, {"V0", "a"}][name, p]
value["harmonic", name_, p_] := well[WellsHarmonic, {"omega"}][name, p]
value["barrier", name_, p_] := with[ScatterBarrier, p, {"V0", "a"}][name, p["E"]]
value["well", name_, p_] := with[ScatterWell, p, {"V0", "a"}][name, p["E"]]
value["step", name_, p_] := with[ScatterStep, p, {"V0"}][name, p["E"]]
value["piecewise", name_, p_] := with[ScatterPiecewise, p, {"edges", "V"}]["solve", p["E"]][name]
value["gaussian", name_, p_] := With[{g = with[PacketsFreeGaussian, p, {"sigma0", "x0", "k0", "m", "hbar"}]}, Which[
  name === "sigma", g["sigma", p["t"]], StringStartsQ[name, "psi"], part[name, g["psi", p["x"], p["t"]]], True, part[name, g["phi", p["k"]]]]]
value["box", name_, p_] := If[name === "phi", FourierBox[p["a"]]["phi", p["k"]], FourierBox[p["a"]]["series_coeff", p["n"], p["L"]]]
value["superpose" | "superpose_harmonic", name_, p_] := With[
  {s = Superpose[If[KeyExistsQ[p, "L"], WellsInfinite[p["L"]], WellsHarmonic[p["omega"]]], p["coeffs"]]},
  If[name === "mean_x", s[name, p["t"]], s[name]]]
value["cat", name_, p_] := with[PhaseSpaceCat, p, {"phase", "kappa", "omega", "m", "hbar"}, {"alpha" -> p["alpha"] . {1, I}}][
  name, Sequence @@ Lookup[p, Select[{"x", "p"}, KeyExistsQ[p, #] &]], p["t"]]
value["hydrogen", name_, p_] := Which[
  StringEndsQ[name, "_matrix"], letter[StringTake[name, 1], Hydrogen[]["position_matrix", p["s1"], p["s2"]]],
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
value["lattice", name_, p_] := with[LatticeOptical, p, {"depth", "d", "m", "hbar"}][name, p["k"], p["band"]]
value["grover", name_, p_] := With[{s = with[GroverSearch, p, {"items", "marked"}]}, Switch[name,
  "success", s[name, p["steps"]], "classical", s[name, p["looks"]], _, part[name, s["amplitudes", p["steps"]][StringDrop[name, -3]]]]]
value["shor", "chance", p_] := with[ShorChance, p, {"base", "modulus", "qubits"}]
value["shor", name_, p_] := With[{r = with[ShorRegister, p, {"period", "qubits"}]},
  If[name === "probability", r[name, p["reading"]], part[name, r["amplitude", p["reading"], p["offset"], p["teeth"]]]]]
value["ions", name_, p_] := With[{g = with[IonsGate, p, {"coupling", "detuning", "nbar"}]}, If[name === "fidelity", g[name, p["t"]], g["populations", p["t"]][name]]]
value["zeno", "driven", p_] := ZenoDriven[p["n"], p["angle"]]
value["zeno", "population", p_] := ZenoPopulation[p["n"], p["angle"]]
value["zeno", "watched", p_] := with[ZenoDecay, p, {"rate", "width", "detuning"}]["watched", p["t"], p["n"]]
value["hbt", "g2", p_] := with[HbtG2, p, {"distance", "statistics", "blur", "axes"}, {"length" -> with[HbtLength, p, {"size", "t", "m", "hbar"}]}]
value["spin", "rotation", p_] := Extract[SpinRotation[p["j"], p["angle"]], p["at"] + 1]
value["spin", "kernel", p_] := SpinKernel[p["j"]][[p["at"] + 1]]
value["spin", name_, p_] := SpinTwist[p["n"], p["angle"]][StringDrop[name, 6]]
value["teleport", "arrow", p_] := letter[p["axis"], TeleportArrows[p["v"], p["quality"]][[p["answer"] + 1]]]
value["condensate", "polylog", p_] := CondensatePolylog[p["order"], p["z"]]
value["condensate", name_, p_] := With[{trap = with[CondensateTrap, p, {"atoms", "axial", "radial", "a", "m", "hbar"}]}, Switch[name,
  "scales", trap[name, p["flight"]][[p["along"] /. {"axial" -> 1, "radial" -> 2}]],
  "fraction", trap[name, p["t"]], _, trap["column", p["x"], p["y"], p["t"]][name]]]
value["bragg", name_, p_] := Module[{out = with[BraggPulse, p, {"order", "rabi", "width", "shape"}, {"step" -> 0.005}]["amplitudes", p["offset"]], at},
  at[order_] := Extract[out["psi"], FirstPosition[out["orders"], order]];
  If[name === "share", Abs[at[p["m"]]]^2, Arg[at[p["order"]]/at[-p["order"]]]]]

(* A row's miss as a share of what it may be, and the rows whose miss is too large or no number at all. *)
miss[row_] := With[{got = value[Sequence @@ StringSplit[row["func"], ".", 2], row["p"]]}, If[NumericQ[got],
  Abs[N[got - row["expected"]]] - row["atol"] - row["rtol"] Abs[row["expected"]], got]]
misses[some_] := Select[some, Not[TrueQ[miss[#] <= 0]] &]

VerificationTest[Length[rows] > 500, True, TestID -> "the reference table is there"]
KeyValueMap[
  Function[{family, some}, If[Not[MemberQ[leftOut, family]],
    VerificationTest[#["id"] & /@ misses[some], {}, TestID -> "reference values: " <> family <> ", " <> ToString[Length[some]]]]],
  GroupBy[rows, First[StringSplit[#["func"], "."]] &]]
