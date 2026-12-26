# The Standard Model lab, from the ground up

The lab draws Feynman diagrams, adds them up and shows rates. Its code (`feynman.js`, `standard-model.js` and `rates.js` in `demos/parts/`) starts from a list of particles, nineteen kinds of vertices and a rule for each. Here all of that is derived, step by step, from what lies below it. As everywhere in [`lean/`](README.md), the theorems are about the formulas in exact arithmetic, with no `sorry` and no axioms beyond Lean's three standard ones.

## Where it starts

What is taken for granted, and nothing else:

1. **Spacetime** is flat with one time and three directions, and fields are functions on it.
2. **The forces** come from the symmetry SU(3) × SU(2) × U(1), which may act differently at every point. **The particles** are those of the lab's table, with a Higgs doublet, and no neutrino of the right hand.
3. **No term of the Lagrangian has more than four powers of energy.** Then the symmetry leaves only one Lagrangian, up to its numbers. That is a theorem of [Physlib](https://github.com/leanprover-community/physlib/blob/d577e9393539346decbdec8d38553ed9aa9fdd24/PhyslibAlpha/Particles/StandardModel/LocalFieldAlgebra/Invariants.lean), `mem_massWeightSubmoduleLE_eight_and_invariant_iff_lagrangian`, and is not repeated here. The proofs below begin with that Lagrangian. The match of its terms with ours, `whole` in the same file as `StandardLagrangian.whole_eq`, is by eye, as the two are written in different ways.
4. **An amplitude is the action at the solution of the field equations**, as far as it goes with all outer lines together. That is what quantum field theory has at the lowest order, without loops.
5. **A rate is $\lvertℳ\rvert^2$ summed over all momenta** that energy and momentum allow, with the usual measure, over the flux.

## What follows

| Statement | Lean |
|---|---|
| **Gauge symmetry.** $D_\mu\psi$ turns as $\psi$ does, $F_{\mu\nu}$ into $UF_{\mu\nu}U^{-1}$, and so the Lagrangian of gauge fields, matter and scalars stays the same, for any group and a turn that differs from point to point. A mass term for the gauge field does not | `GaugeField.cov_turned`, `GaugeField.strength_turned`, `GaugeField.lagrangian_invariant`, `GaugeField.smooth_invariant`, `GaugeField.mass_not_invariant` |
| **Colour.** The lab's table of $f^{abc}$ and its eight matrices belong together: $[T^a, T^b] = if^{abc}T^c$, Jacobi's identity, $4/3$ and $3$, and every entry of its table of colour sums | `Colour.algebra`, `Colour.f_listed`, `Colour.jacobi`, `Colour.casimir_quark`, `Colour.casimir_gluon`, `Colour.fierz`, `Colour.quark_quark`, `Colour.quarks_to_gluons`, `Colour.four_gluons` |
| **The Higgs field** may be taken as $(0, (v + H)/\sqrt2)$ everywhere. Then $m_W = gv/2$, $m_Z = m_W/\cos\theta$, the photon stays without a mass, and electric charge is the only generator that leaves the vacuum alone | `Electroweak.unitary_gauge`, `Electroweak.kinetic_eq`, `Electroweak.potential_eq`, `Electroweak.unbroken` |
| **Charges.** Photon and Z meet matter with $Q$ and $T_3 - Q\sin^2\theta$, and the lab's four strengths fit this Lagrangian exactly | `Electroweak.coupling_eq`, `Electroweak.charges_fit`, `Electroweak.strengths_fit` |
| **Masses and mixing of the quarks.** Any two Yukawa matrices can be turned into masses $\ge 0$ and one unitary matrix at the W. Photon, Z, gluon and Higgs change no flavour | `Mixing.exists_masses`, `Mixing.quark_masses`, `Mixing.lepton_masses`, `Mixing.neutral_stays` |
| **The lab's mixing matrix** is a product of three rotations with a phase in one of them, so its rows and columns are orthonormal. The number that tells matter from antimatter goes with the sine of that phase, and no choice of phases for the quarks takes it away | `Mixing.ckm_eq_turns`, `Mixing.ckm_orthogonal`, `Mixing.ckm_phase`, `Mixing.phase_stays` |
| **There are nineteen vertices.** In fields that have a mass and a charge the electroweak Lagrangian is the free part plus exactly sixteen terms, and three more have gluons | `WeakVertices.lagrangian_eq`, `Gluons.split`, `Gluons.quark_split` |
| **The rule of each** is $i$ times its term, signs and factors for alike lines included, and is what `meet` in the code works out, whichever line leaves | `Rules.three_cubic`, `Rules.four_quartic`, `WeakVertices.rule_WWA`, `WeakVertices.rule_ffW`, `WeakVertices.rule_HHHH`, `WeakVertices.meetThree_fits`, `WeakVertices.meetFour_fits`, `Gluons.three_rule`, `Gluons.four_rule`, `Gluons.quark_gluon` |
| **Outer lines.** The lab's spinors solve Dirac's equation, its polarisations are transverse, and their sums are $\not p \pm m$ and $-g^{\mu\nu} + p^\mu p^\nu/m^2$ | `Spinors.outer_dirac`, `Spinors.u_sum`, `Spinors.v_sum`, `Polarisation.massive_sum`, `Polarisation.light_sum` |
| **Lines inside.** What `travel` does is $i$ times the inverse of the free part of the Lagrangian, for a fermion, a W or Z, a photon or gluon in Feynman's gauge, and the Higgs | `Spinors.travel_inverse`, `Polarisation.proca_inverse`, `Polarisation.light_inverse`, `Polarisation.higgs_inverse` |
| **Diagrams.** A field solves the field equations if and only if it is the sum of all tree diagrams | `Trees.solves_iff` |
| `build` lists every diagram, and each one once, however it is drawn | `Trees.mem_trees`, `Trees.trees_nodup`, `Trees.drawn_once` |
| It does not matter on which outer line the diagrams end | `Amplitudes.is_action`, `Amplitudes.any_last` |
| **The one sign** that the lab puts in front of a diagram, from the order of the ends of its fermion lines, is what fields that anticommute give. Two diagrams with two alike fermions swapped have opposite signs | `Signs.sign_eq`, `Signs.exchange`, `Signs.amplitude_code` |
| **From the Lagrangian to the lab's sum.** For any Lagrangian of bosons and fermions with vertices of three and four lines, and momenta that add up to 0: the lab's sum, over its list of diagrams, vertex by vertex in ordinary numbers and with one sign for each, is the action at the solution of the field equations. Each propagator has to undo the free part of its particle, so no line inside may itself be a free particle | `Waves.lab_amplitude`, `Matter.inside`, `Diagrams.lab_sum` |
| **The Standard Model as one theory.** The Lagrangian of SU(3) × SU(2) × U(1), with Feynman's gauge term, says about two, three and four waves exactly what the lab's lines and vertices say, for any masses and any unitary mixing matrix | `StandardLagrangian.whole_eq`, `StandardRules.free_from_lagrangian`, `StandardRules.cubic_from_lagrangian`, `StandardRules.quartic_from_lagrangian`, `StandardTheory.one_lagrangian`, `StandardTheory.any_numbers` |
| **So for every reaction the lab's sum is the Standard Model's amplitude** at the lowest order: any number of outer lines, any particles and any waves, as long as no line inside is on a mass shell | `StandardTravel.undone`, `StandardTheory.standard_model` |
| **For two different charged leptons** that is photon, Z and Higgs exchange, and there are momenta that meet all conditions, whatever the masses | `StandardTheory.lepton_pairs`, `StandardTheory.photon_part`, `StandardTheory.electron_muon` |
| **Gauge invariance of the result.** A photon's or gluon's momentum in place of its polarisation gives 0: light on an electron, and four gluons | `Traces.compton_ward`, `Gluons.ward`, `Gluons.four_ward` |
| **Phase space** of two is $`q/(16\pi^2E)\,d\Omega`$, and of three it is flat in two of the energies. The lab's formulas for cross sections and widths follow, and its steps towards a peak leave the integral as it is | `Kinematics.two_body`, `ThreeBody.dalitz_flat`, `ThreeBody.three_body`, `Reactions.cross_section`, `Reactions.width_two`, `Reactions.width_three`, `Reactions.steps` |
| **The sums over 16 points** in place of integrals are exact for polynomials up to the degree 31 | `Quadrature.zeros`, `Quadrature.exact`, `Quadrature.not_exact` |

## Rates, from the spinors to the number

With the same waves, rules and phase space, the textbook results that the lab's own tests use:

| Reaction | Result | Lean |
|---|---|---|
| e⁻e⁺ → μ⁻μ⁺ | $4\pi\alpha^2/3s$, with both masses, and with the Z | `Textbook.muon_pairs`, `Textbook.neutral_pairs` |
| e⁻e⁻ → e⁻e⁻ and e⁻e⁺ → e⁻e⁺ | Møller's and Bhabha's formulas, far above the electron's mass | `Textbook.moller_bhabha`, `Textbook.moller_bhabha_angular` |
| Light on an electron | Klein and Nishina's formula, in total too, and Thomson's limit | `Textbook.klein_nishina`, `Textbook.klein_total`, `Textbook.thomson` |
| e⁻e⁺ → γγ | with the electron's mass | `Textbook.into_light` |
| Quark on quark, quarks and gluons, gluon on gluon | averaged over colours and helicities, for quarks without a mass | `Textbook.quarks_unlike`, `Textbook.quarks_alike`, `GluonRates.quarks_and_gluons`, `GluonRates.gluons_and_gluons` |
| Decay of the muon | $G_F^2m^5/192\pi^3$, for an electron without a mass and a W that carries little momentum | `Traces.muon_decay`, `Textbook.muon_rate` |
| Z and W into matter | any masses | `Textbook.boson_rate`, `Textbook.boson_rates` |
| Higgs into matter, into W and Z on and off their mass shell | as `toFermions` and `toBosons` | `Textbook.higgs_rate`, `HiggsDecays.on_shell`, `HiggsDecays.off_shell`, `HiggsDecays.narrow` |

The formulas with loops are taken from the integral on: the shift of the charge and all its chains (`Loops.closed_eq`, `Loops.loop_eq`, `Loops.chains`), and the Higgs into light and gluons (`HiggsLoops.triangle_re`, `HiggsLoops.triangle_im`, `HiggsLoops.half_loop`, `HiggsLoops.one_loop`, `HiggsLoops.heavy`).

## What is not proved

- **That a loop diagram gives its integral.** The integrals over what goes round in a loop are infinite until they are handled with care, and Mathlib has no tools for that yet.
- **Why the action at the solution of the field equations is the amplitude, and why $\lvertℳ\rvert^2$ over all momenta is a rate.** These are points 4 and 5 above.
- **A right-handed neutrino in the lines.** The lab's neutrino has the propagator of a full spinor, $i\not p/p^2$. For that `one_lagrangian` has one term more than the symmetry gives: a free right-handed neutrino, which no vertex touches and which changes no number.
- **That the diagrams `build` leaves out are 0.** In `standard_model` each line inside has all 18 names in turn, and `build` takes only those that a vertex allows. The others are 0 because a wave has no part of that name. That is plain from the definitions, but not a theorem of its own. And colours are part of a wave there, where the code has a table for them.
- **The gauge.** Photon and gluon have Feynman's gauge term, W and Z are in unitary gauge. That tree diagrams give the same in another gauge is shown only in the cases above, in which a momentum in place of a polarisation gives 0.
- **The width of a line inside.** The code gives W, Z, top quark and Higgs a width, so that nothing is divided by 0 at a peak. With it `travel` is no longer the inverse of the free part. That is an approximation of the lab.
- **Factors for the strong force** in the Higgs decays into quarks and gluons are numbers from the literature.
- **The angular laws in the mirror.** [The SymPy checks](../tests/symbolic/standard-model.py) evaluate the angular average of two massless neutrino momenta in a timelike pair's rest frame (apart from the common two-body phase-space factor), check the tensor under a boost and contract it with the polarised muon and electron momenta. They recover the Michel polynomial with its common mass factor, its integrated angular law, and the partially polarised cobalt expression from an allowed-transition spin ensemble. They also hold the lab's angular coefficient and hemisphere probability against those expressions at sixty settings. These checks assume the tree-level weak amplitude, the allowed cobalt model and a massless electron in muon decay. They are exact symbolic identities and numerical comparisons, not Lean theorems; the two angular laws remain open here.
- **The code, and rounding.** That the functions in `demos/parts/` do what is written here is not proved. [`bridge/parts/feynman.py`](bridge/parts/feynman.py) checks it, whenever the lab or the proofs change: it solves the field equations of `StandardFields` with fields that anticommute, without any diagrams, and compares with what the lab gives. In 32 reactions that is $ℳ$ itself for every choice of helicities, sign and phase included, and in 14 with quarks and gluons it is $\lvertℳ\rvert^2$ over all colours. All nineteen kinds of vertex are among them, and they agree to twelve digits. Also only checked is that Newton's steps in `gauss` find every zero.

## What turned up

No mistake in the rules, the signs, the colours or the formulas for rates. One small thing to know: the lab gives a W inside a diagram its full width at any energy, also far below its mass, where it could hardly decay. That takes 0.07% off the rate of the muon's decay.
