(* ::Package:: *)

(* Wigner functions, and an oscillator's cat state losing energy. *)

define[PhaseSpaceWigner, {"psi", "grid", "p", "hbar" -> 1},
  "the Wigner function of a wavefunction at every point of a periodic grid and every momentum in the list p.",
  Module[{psi, n = #grid["n"], dx = #grid["dx"], p = N[Flatten[{#p}]], hbar = N[#hbar], waves, far},
    positive[#, "hbar"];
    If[Head[#grid] =!= GridPeriodic, refuse["a Wigner function needs a periodic grid"]];
    psi = N[fits[First[#grid], #psi]];
    If[Max[Abs[p]] > Pi hbar/(2 dx) (1 + 10^-12), refuse["|p| must not exceed Pi hbar/(2 dx)"]];
    waves = Exp[2. I dx/hbar KroneckerProduct[p, Range[0, Quotient[n - 1, 2]]]];
    (* The sum over -s is the conjugate of the one over s. *)
    Table[far = Min[i - 1, n - i];
      Re[waves[[All, ;; far + 1]] . (Conjugate[psi[[i ;; i + far]]] psi[[i ;; i - far ;; -1]] Prepend[ConstantArray[2., far], 1.])],
      {i, n}] dx/(Pi hbar)] &]

defineObject[PhaseSpaceCat, {"alpha", "phase" -> 0, "kappa" -> 0, "omega" -> 1, Splice[masses]},
  "the oscillator state |alpha> + e^(i phase)|-alpha>, normalised, which then loses energy at the rate kappa.",
  Module[{cross},
    positive[#, "omega", "m", "hbar"]; nonnegative[#, "kappa"];
    cross = Exp[-2 abs2[#alpha]] Cos[#phase];
    If[TrueQ[1 + cross <= 0], refuse["an odd cat needs a non-zero alpha"]];
    Join[#, <|"x0" -> Sqrt[#hbar/(#m #omega)], "cross" -> cross|>]] &]
member[PhaseSpaceCat, "amplitude", {"t" -> 0}, #alpha Exp[-I #omega #t - #kappa #t/2] &]
member[PhaseSpaceCat, "coherence", {"t" -> 0}, Exp[-2 abs2[#alpha] (1 - Exp[-#kappa #t])] &]
member[PhaseSpaceCat, "mean_n", {"t" -> 0}, Exp[-#kappa #t] abs2[#alpha] (1 - #cross)/(1 + #cross) &]
member[PhaseSpaceCat, "purity", {"t" -> 0}, Module[{s = Exp[-2 abs2[#self["amplitude", #t]]], g = #self["coherence", #t], phase = #phase},
  (* Re[(1 + g s e^(i phase))^2] + |s + g e^(i phase)|^2, for real g and s *)
  (1 + 2 g s Cos[phase] + g^2 s^2 Cos[2 phase] + s^2 + 2 s g Cos[phase] + g^2)/(2 (1 + #cross)^2)] &]
member[PhaseSpaceCat, "wigner", {"x", "p", "t" -> 0}, Module[{xi, eta, b = Sqrt[2] #self["amplitude", #t], u, v},
  {xi, eta} = mesh[#x/#x0, #p #x0/#hbar]; {u, v} = {Re[b], Im[b]};
  (Exp[-(xi - u)^2 - (eta - v)^2] + Exp[-(xi + u)^2 - (eta + v)^2]
    + 2 #self["coherence", #t] Exp[-xi^2 - eta^2] Cos[#phase + 2 (eta u - xi v)])/(2 (1 + #cross) Pi #hbar)] &]
member[PhaseSpaceCat, "density", {"x", "t" -> 0}, Module[{xi = #x/#x0, b = Sqrt[2] #self["amplitude", #t], u, v},
  {u, v} = {Re[b], Im[b]};
  (Exp[-(xi - u)^2] + Exp[-(xi + u)^2] + 2 #self["coherence", #t] Exp[-xi^2 - u^2] Cos[#phase - 2 xi v])/(2 (1 + #cross) Sqrt[Pi] #x0)] &]
