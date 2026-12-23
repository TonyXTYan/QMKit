(* ::Package:: *)

(* Two particles at a time: a Bell test, an eraser, ghost imaging, a beam splitter, reference frames and atoms counted in pairs. *)

(* -- the CHSH test on a singlet -- *)

define[BellCorrelation, {"a", "b", "visibility" -> 1}, "the correlation of the outcomes at the angles a and b.",
  (share[#, "visibility"]; -#visibility Cos[#a - #b]) &]
define[BellProbabilities, {"a", "b", "visibility" -> 1}, "the chances of the four outcomes, pp, pm, mp and mm.",
  With[{mean = BellCorrelation[#a, #b, #visibility]}, <|"pp" -> (1 + mean)/4, "pm" -> (1 - mean)/4, "mp" -> (1 - mean)/4, "mm" -> (1 + mean)/4|>] &]
define[BellLocalCorrelation, {"a", "b"}, "the correlation in the local model where each pair shares a random direction in the plane.",
  -1 + 2 Abs[Mod[#a - #b, 2 Pi, -Pi]]/Pi &]
define[BellChsh, {"E"}, "|E1 - E2 + E3 + E4| for the settings (a, b), (a, b'), (a', b), (a', b').",
  (If[Not[ListQ[#E] && Length[#E] == 4], refuse["chsh needs four correlations"]]; Abs[{1, -1, 1, 1} . #E]) &]
define[BellEstimate, {"counts"}, "the correlations and S with their errors, from four rows of counts {pp, pm, mp, mm}.",
  Module[{all, lead, means, sigma},
    If[Dimensions[#counts] =!= {4, 4}, refuse["estimate needs four rows of four counts"]];
    If[Not[AllTrue[Flatten[#counts], TrueQ[# >= 0] &]], refuse["counts must not be negative"]];
    all = Total[#counts, {2}]; lead = #counts . {1, -1, -1, 1};
    means = MapThread[If[#2 == 0, 0, #1/#2] &, {lead, all}];
    (* The spread under a uniform prior, which stays honest for few counts. *)
    sigma = Sqrt[(1 - (lead/(all + 2))^2)/(all + 3)];
    <|"E" -> means, "sigma_E" -> sigma, "S" -> BellChsh[means], "sigma_S" -> Sqrt[sigma . sigma]|>] &]

(* -- a double slit whose partner particle carries a record of the path -- *)

define[EraserVisibility, {"theta", "coherence" -> 1}, "the contrast of the fringes among the signals with one answer.",
  (share[#, "coherence"]; #coherence Abs[Sin[#theta]]) &]
define[EraserDistinguishability, {"theta"}, "how much the partner's answer says about the slit.", Abs[Cos[#theta]] &]
defineObject[EraserSlits, {"separation", "width", "wavelength" -> 1, "distance" -> 1},
  "two slits of this width with their middles this separation apart, and a screen at distance.",
  (positive[#, "separation", "width", "wavelength", "distance"];
    If[TrueQ[#width > #separation], refuse["the slits overlap: width must not exceed separation"]];
    Append[#, "fringe" -> #wavelength #distance/#separation]) &]
member[EraserSlits, "total", {"x"}, With[{s = #width/(#wavelength #distance)}, s Sinc[Pi s #x]^2] &]
member[EraserSlits, "joint", {"x", "theta", "phase" -> 0, "coherence" -> 1}, Module[{half = #self["total", #x]/2, wave},
  share[#, "coherence"];
  wave = half #coherence Sin[#theta] Cos[2 Pi #x/#fringe - #phase];
  <|"plus" -> half + wave, "minus" -> half - wave|>] &]

(* -- ghost imaging: each joint density is a sum of Gaussians, alike along x and y -- *)

part[weight_, var_, cov_] := <|"weight" -> weight, "var" -> var, "cov" -> cov|>
source[position_, momentum_] := <|"position" -> position, "momentum" -> momentum,
  "product" -> Sqrt[Total[2 #weight (#var - #cov) & /@ position] Total[2 #weight (#var + #cov) & /@ momentum]]|>
defineObject[GhostEntangled, {"delta", "spread"}, "pairs in the pure state with x1 - x2 spread by delta and (x1 + x2)/2 by spread.",
  (positive[#, "delta", "spread"]; With[{d = #delta^2, s = #spread^2},
    source[{part[1, s + d/4, s - d/4]}, {part[1, 1/(16 s) + 1/(4 d), 1/(16 s) - 1/(4 d)]}]]) &]
defineObject[GhostClassical, {"delta", "spread"}, "two separate packets round one centre drawn at random.",
  (positive[#, "delta", "spread"]; If[TrueQ[#delta > 2 #spread], refuse["classical pairs need delta <= 2 spread"]];
    With[{d = #delta^2, s = #spread^2}, source[{part[1, s + d/4, s - d/4]}, {part[1, 1/(2 d), 0]}]]) &]
(* Of the bunched pairs, x1 - x2 has the variance minus and (x1 + x2)/2 has var/2. *)
bunched[var_, grain_] := With[{minus = 2 var grain/(2 var + grain)},
  {part[1/(1 + minus/(2 var)), var, 0], part[minus/(2 var + minus), var/2 + minus/4, var/2 - minus/4]}]
defineObject[GhostThermal, {"delta", "spread"}, "two photons at a time from a chaotic beam.",
  (positive[#, "delta", "spread"]; With[{d = #delta^2, var = #spread^2}, With[{far = 1/(4 var) + 1/(2 d)},
    source[bunched[var, d], bunched[far, d far/var]]]]) &]

gauss[x_, var_] := Exp[-x^2/(2 var)]/Sqrt[2 Pi var]
planar[p_] := If[MemberQ[{"position", "momentum"}, p["plane"]], p[p["plane"]], refuse["plane must be position or momentum, got ", p["plane"]]]
openings[rects_] := If[MatrixQ[rects] && Last[Dimensions[rects]] == 4 && AllTrue[rects, TrueQ[#[[1]] < #[[2]] && #[[3]] < #[[4]]] &], rects,
  refuse["an object is a list of rectangles {x0, x1, y0, y1} with x0 < x1 and y0 < y1"]]
between[{lo_, hi_}, middle_, var_] := (Erf[(hi - middle)/Sqrt[2 var]] - Erf[(lo - middle)/Sqrt[2 var]])/2
Scan[Function[kind,
  member[kind, "parts", {"plane"}, planar];
  member[kind, "joint", {"plane", "first", "second"}, Module[{p = #}, Total[Function[g, With[{slope = g["cov"]/g["var"], left = g["var"] - g["cov"]^2/g["var"]},
    g["weight"] Times @@ MapThread[gauss[#1, g["var"]] gauss[#2 - slope #1, left] &, {p["first"], p["second"]}]]] /@ planar[p]]] &];
  member[kind, "beam", {"plane", "x", "y"}, Module[{x, y}, {x, y} = mesh[#x, #y];
    Total[Function[g, g["weight"] gauss[x, g["var"]] gauss[y, g["var"]]] /@ planar[#]]] &];
  member[kind, "click", {"plane", "rects"}, Module[{rects = openings[#rects]},
    Total[Function[g, g["weight"] Total[between[#[[;; 2]], 0, g["var"]] between[#[[3 ;;]], 0, g["var"]] & /@ rects]] /@ planar[#]]] &];
  member[kind, "image", {"plane", "rects", "x", "y"}, Module[{rects = openings[#rects], x = Flatten[{#x}], y = Flatten[{#y}], out},
    out = Total[Function[g, With[{slope = g["cov"]/g["var"], left = g["var"] - g["cov"]^2/g["var"]},
      g["weight"] Transpose[gauss[x, g["var"]] between[#[[;; 2]], slope x, left] & /@ rects] .
        (gauss[y, g["var"]] between[#[[3 ;;]], slope y, left] & /@ rects)]] /@ planar[#]];
    If[ListQ[#x] || ListQ[#y], out, out[[1, 1]]]] &]],
  {GhostEntangled, GhostClassical, GhostThermal}]

(* -- two particles at a beam splitter -- *)

kinds = <|"bosons" -> 1, "fermions" -> -1, "coherent" -> 0|>;
sign[p_, allowed_] := If[MemberQ[allowed, p["statistics"]], kinds[p["statistics"]],
  refuse["statistics must be one of ", StringRiffle[allowed, ", "], ", got ", p["statistics"]]]
define[HomOverlap, {"delay", "sigma", "detuning" -> 0, "angle" -> 0, "purity" -> 1}, "how alike two Gaussian packets are that arrive delay apart.",
  (positive[#, "sigma", "purity"]; share[#, "purity"];
    #purity Cos[#angle]^2 Exp[-(#purity #sigma #delay)^2 - (#detuning/#sigma)^2/4]) &]
define[HomProbabilities, {"overlap", "reflectivity" -> 1/2, "statistics" -> "bosons"},
  "the chances of one particle in each output, or both in the first or the second.",
  Module[{r = #reflectivity, t = 1 - #reflectivity, s = sign[#, {"bosons", "fermions"}] #overlap},
    share[#, "overlap", "reflectivity"];
    <|"coincidence" -> r^2 + t^2 - 2 r t s, "first" -> r t (1 + s), "second" -> r t (1 + s)|>] &]
define[HomVisibility, {"overlap", "reflectivity" -> 1/2}, "the depth of the dip against distinguishable particles.",
  (share[#, "overlap", "reflectivity"]; With[{rt = #reflectivity (1 - #reflectivity)}, 2 rt #overlap/(1 - 2 rt)]) &]
define[HomClassical, {"overlap", "reflectivity" -> 1/2}, "the coincidences of two light pulses with a random phase, against pulses far apart.",
  (share[#, "overlap", "reflectivity"]; 1 - 2 #reflectivity (1 - #reflectivity) #overlap) &]

(* -- jumping onto a quantum particle -- *)

square[psi_] := If[MatrixQ[psi] && Equal @@ Dimensions[psi] && EvenQ[Length[psi]], Length[psi],
  refuse["psi must be square with an even side, got the dimensions ", Dimensions[psi]]]
define[FramesChange, {"psi"}, "the state as seen from the first particle: psi'(qB, qC) = psi(-qC, qB - qC). Three times is none.",
  Module[{psi = #psi, n = square[#psi]}, Transpose[Table[RotateRight[psi[[Mod[-c, n] + 1]], c - n/2], {c, 0, n - 1}]]] &]
define[FramesPurity, {"psi"}, "the purity of either particle alone.", (square[#psi];
  With[{all = Total[abs2[#psi], 2]}, If[TrueQ[all == 0], refuse["the zero state has no purity"]];
    Total[abs2[#psi . ConjugateTranspose[#psi]], 2]/all^2]) &]

(* -- atoms that arrive together or apart -- *)

define[HbtLength, {"size", "t", Splice[masses]}, "how far apart two atoms still show their kind, after a flight t from a source of this size.",
  (positive[#, "size", "t", "m", "hbar"]; #hbar #t/(#m #size)) &]
define[HbtG2, {"distance", "length", "statistics" -> "bosons", "blur" -> 0, "axes" -> 1},
  "pairs at this distance against pairs of unrelated atoms.",
  Module[{wide = #length^2 + 4 #blur^2, s = sign[#, Keys[kinds]]},
    positive[#, "length"]; whole[#, 1, "axes"]; nonnegative[#, "blur"];
    1 + s (#length/Sqrt[wide])^#axes Exp[-#distance^2/wide]] &]
define[HbtFilling, {"density", "length", "axes" -> 1}, "how full the fullest state is on average.",
  (positive[#, "density", "length"]; whole[#, 1, "axes"]; #density (Sqrt[2 Pi] #length)^#axes) &]
