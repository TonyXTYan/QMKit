(* ::Package:: *)

(* An oscillator whose position is watched all the time, and a force that answers. Its states are Gaussian: <|"x", "p", "xx", "pp", "xp"|>, the means, the variances and
   the covariance. Everything here is a formula. *)

define[FeedbackFilteredMoments, {"omega", "gain", "bandwidth", "noise", "m" -> 1},
  "stationary second moments and energies for feedback against the derivative of a noisy filtered position.",
  wideProducts[(positive[#, "omega", "gain", "bandwidth", "m"]; nonnegative[#, "noise"];
    With[{xx = #gain #noise/2, zz = #bandwidth #noise/2},
      With[{vv = (#omega^2 + #gain #bandwidth) xx, inferred = #m #omega^2 xx},
        <|"xx" -> xx, "xv" -> 0, "xz" -> 0, "vv" -> vv, "vz" -> -#gain zz, "zz" -> zz,
          "potential" -> inferred/2, "kinetic" -> #m vv/2, "total" -> (inferred + #m vv)/2, "inferred" -> inferred|>]]) &]]

defineObject[FeedbackOscillator, {"strength", "efficiency" -> 1, "heating" -> 0, "omega" -> 1, "m" -> 1, "hbar" -> 1},
  "an oscillator whose position is measured all the time, by the jump Sqrt[strength] x: where its variances settle, its purity, and the floor that no force gets its energy below.",
  (positive[#, "strength", "omega", "m", "hbar"]; nonnegative[#, "heating"];
    If[wrong[#efficiency, 0 < # <= 1 &], refuse["efficiency must lie in (0, 1], got ", #efficiency]];
    With[{kick = #hbar^2 (#strength + #heating), seen = 4 #efficiency #strength, spring = #m #omega^2},
      (* 4 eta k xp^2 + 2 m omega^2 xp = hbar^2 (k + heating), written so that it keeps its digits when little is seen. *)
      With[{xp = kick/(spring + Sqrt[spring^2 + seen kick])}, With[{xx = Sqrt[2 xp/(seen #m)]},
        Join[#, <|"variances" -> <|"xx" -> xx, "pp" -> #m xx (spring + seen xp), "xp" -> xp|>, "purity" -> Sqrt[#efficiency #strength/(#strength + #heating)],
          "floor" -> spring xx + seen xx xp/2 + #omega xp|>]]]]) &]
member[FeedbackOscillator, "thermal", {"nbar" -> 0}, (nonnegative[#, "nbar"];
  With[{size = (#nbar + 1/2) #hbar}, <|"x" -> 0, "p" -> 0, "xx" -> size/(#m #omega), "pp" -> size #m #omega, "xp" -> 0|>]) &]
gaussian[p_, state_] := (
  If[Not[AssociationQ[state]] || Not[SubsetQ[Keys[state], {"x", "p", "xx", "pp", "xp"}]], refuse["a state is <|\"x\", \"p\", \"xx\", \"pp\", \"xp\"|>, got ", state]];
  If[TrueQ[Not[N[state["xx"]] > 0]] || TrueQ[Not[N[state["pp"]] > 0]] || TrueQ[N[state["xx"] state["pp"] - state["xp"]^2] < N[p["hbar"]]^2/4 (1 - 10.^-9)],
    refuse["no state has these variances: xx pp - xp^2 must be at least hbar^2/4"]];
  state)
member[FeedbackOscillator, "energy", {"state"}, With[{s = gaussian[#, #state]}, (s["p"]^2 + s["pp"])/(2 #m) + #m #omega^2 (s["x"]^2 + s["xx"])/2] &]

(* a - Sin[a], which loses its digits where a is a small machine number. *)
lessSine[a_] := If[MachineNumberQ[a] && Abs[a] < 0.5, Total[Table[-(-1)^k a^(2 k + 1)/(2 k + 1)!, {k, 1, 9}]], a - Sin[a]]
member[FeedbackOscillator, "stepper", {"dt"}, (positive[#, "dt"]; FeedbackStepper[KeyDrop[#, "self"]]) &]
FeedbackStepper::usage = "FeedbackStepper is what FeedbackOscillator[...][\"stepper\", dt] gives: steps of dt with a force that holds still, whose record is the mean of a step.";
FeedbackStepper[data_Association][name_String, given___] := guard[ask[FeedbackStepper, data, name, {given}]]
(* The state after the step if nobody looked, the area under x, its variance, and how it goes together with x and p. *)
ahead[q_, state_, force_] := Module[{s = gaussian[q, state], w = q["omega"], m = q["m"], a, turn, area, push, kick, one, two, stir, v, both},
  a = w q["dt"]; v = 1 - Cos[a]; If[MachineNumberQ[a], v = 2 Sin[a/2]^2];
  turn = {{Cos[a], Sin[a]/(m w)}, {-m w Sin[a], Cos[a]}};
  area = {Sin[a]/w, v/(m w^2)};
  push = {v/(m w^2), Sin[a]/w, lessSine[a]/(m w^3)};
  kick = q["hbar"]^2 (q["strength"] + q["heating"])/w; one = lessSine[a]; two = lessSine[2 a]/4;
  stir = {{kick two/(m w)^2, kick Sin[a]^2/(2 m w)}, {kick Sin[a]^2/(2 m w), kick (a - two)}};
  both = {{s["xx"], s["xp"]}, {s["xp"], s["pp"]}};
  <|"mean" -> turn . {s["x"], s["p"]} + push[[;; 2]] force, "both" -> turn . both . Transpose[turn] + stir, "area" -> area . {s["x"], s["p"]} + push[[3]] force,
    "vary" -> area . both . area + kick (2 one - two)/(m w^2)^2 + q["dt"]/(4 q["efficiency"] q["strength"]),
    "with" -> turn . both . area + {kick v^2/(2 m^2 w^3), kick (two - one)/(m w^2)}|>]
settle[at_, off_] := With[{mean = at["mean"] + at["with"] off/at["vary"], both = at["both"] - KroneckerProduct[at["with"], at["with"]]/at["vary"]},
  <|"x" -> mean[[1]], "p" -> mean[[2]], "xx" -> both[[1, 1]], "pp" -> both[[2, 2]], "xp" -> both[[1, 2]]|>]
member[FeedbackStepper, "follow", {"state", "record", "force" -> 0}, With[{at = ahead[#, #state, #force]}, settle[at, #record #dt - at["area"]]] &]
member[FeedbackStepper, "step", {"state", "noise", "force" -> 0}, With[{at = ahead[#, #state, #force]}, With[{off = #noise Sqrt[at["vary"]]},
  <|"state" -> settle[at, off], "record" -> (at["area"] + off)/#dt|>]] &]

member[FeedbackOscillator, "control", {"gain", "stiffness" -> Automatic}, Module[{p = #, w = #omega, m = #m, own = #variances, seen = 4 #efficiency #strength, stiffness, pull, bx, bp, pp, wander, spread},
  positive[p, "gain"];
  stiffness = If[p["stiffness"] === Automatic, w p["gain"]^2/(Sqrt[4 w^2 + p["gain"]^2] + 2 w), p["stiffness"]];
  pull = w^2 + stiffness;
  If[wrong[pull, # > 0 &], refuse["stiffness must be above -omega^2"]];
  (* Stirred by the record's noise: 0 = A s + s A^T + b b^T. These are b^2, and the product of the two is seen xx xp. *)
  bx = seen own["xx"]^2; bp = seen own["xp"]^2; pp = (bp + m^2 pull bx)/(2 p["gain"]);
  wander = <|"xx" -> (pp/m + p["gain"] m bx/2 + seen own["xx"] own["xp"])/(m pull), "pp" -> pp, "xp" -> -m bx/2|>;
  spread = Merge[{own, wander}, Total];
  FeedbackControl[<|"gain" -> p["gain"], "stiffness" -> stiffness, "m" -> m, "wander" -> wander, "spread" -> spread, "energy" -> spread["pp"]/(2 m) + m w^2 spread["xx"]/2|>]] &]
FeedbackControl::usage = "FeedbackControl is what FeedbackOscillator[...][\"control\", gain] gives: the force -gain p - m stiffness x, and what it comes to in the long run.";
FeedbackControl[data_Association][name_String, given___] := guard[ask[FeedbackControl, data, name, {given}]]
member[FeedbackControl, "force", {"state"}, -#gain #state["p"] - #m #stiffness #state["x"] &]
