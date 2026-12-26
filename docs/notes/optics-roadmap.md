# Shared educational optics: status and tests

Scope: [#159](https://github.com/TonyXTYan/QMKit/issues/159) and [#172](https://github.com/TonyXTYan/QMKit/issues/172), [#173](https://github.com/TonyXTYan/QMKit/issues/173), [#174](https://github.com/TonyXTYan/QMKit/issues/174), [#175](https://github.com/TonyXTYan/QMKit/issues/175), [#176](https://github.com/TonyXTYan/QMKit/issues/176). This is a proposed sequence for small, independent changes, not a commitment that any of the models below describes a particular laboratory device. Keep all the examples educational; distinguish illustrations, idealised models and comparisons with experiments. Do not fit parameters to the reported mismatches and call the result a prediction.

## What is already shared

As of 7a98ad1 (#163 merged), photon pairs and the laser bench are no longer independently implementing crystal optics.

| Responsibility | Current location | Status |
|---|---|---|
| Material records, wavelength bounds, polarisations, index-fit sources, thermal and poling conventions | `js/crystals.js` (`crystals`, `index`, `Cut`) | Shared JS source. Some temperature ranges are given; not all fit domains or uncertainties are represented. |
| Wave vectors, phase matching, angular and spectral dependence | `Cut`, `matchAngle`, `matchPeriod`, `matchTemperature` | Shared, with independent NumPy/SymPy reference tests. |
| Spontaneous pairs and conditional spectra | `pairOf`, `joint`, `purity`, `exchange`, `rate`, used by `demos/spdc.js` | Quantum pair-statistics model, not a coherent classical conversion solver. |
| Idealised second harmonic, conversion fractions and finite-beam/pulse estimates | `double`, `focusing`, `given`, `doubleBeam`; `demos/parts/doubling.js` converts the bench's units and supplies its temporal illustration | Shared material data, separate bench adapter. Power-fraction output, no complex generated field or broadband propagation. |
| Laser source and pulse/comb illustration | `demos/parts/laser.js`, `demos/parts/pulses.js` | Source models are independent of the drawing. The comb reports spacing and offset and has a spectral envelope; it is not an independently specified set of complex teeth. Octave broadening is an illustration. |
| Amplification | `demos/parts/amplify.js`, `demos/parts/laser.js`, `demos/laser.js` | The standalone amplifier has a finite-energy/noise teaching model. The laser bench uses a steady-light estimate. Its pulse envelope through an amplifier is not calculated. |

The crystal module is a JavaScript module beside the multi-language QMKit API, not already an API in every language. Keep existing SPDC and laser setting names, units, and links working. No changes to the rendering or to the bundle are needed for this note.

## Milestone A: model domains and provenance (#172, #173, #159)

The documented KTP comparison in [Build a laser](../laser.md#against-real-lasers) reports a discrepancy in absolute matching temperature and a discrepancy in converted power in a high-strength case. The photon-pair guide has comparisons with similar temperature disagreements. They are independent observations of model limitations, not calibration data for correcting unknown equipment.

First make the lab's claims honest. Put fit-source, fit wavelength range, known temperature domain, and uncertainty availability in one record exposed by the shared crystal module. Distinguish a known in-range value, a formula extrapolation, an unknown fit domain, and a non-finite/unsupported numerical result. A temperature-independent index model has no measured temperature dependence just because the caller can set a temperature. A nominal range and a calibrated uncertainty are different. Do not infer one from the other. Keep existing index functions compatible; the status accompanies the output rather than silently changing a value.

In both labs, display consistently worded model-status information next to predicted matching temperature and conversion figures. An uncertainty notice must not fabricate an error bar. Retain the two experimental discrepancies and label the present propagation model idealised and lossless. Do not add a fabricated high-strength cutoff, empirical gain correction or per-specimen offset. A physical absorption or thermal model, fitted coefficients, and comparisons against independent experimental specimens are separate research matters; the educational lab does not imply those have been completed.

Acceptance:
- Each material's status agrees with its recorded range, including endpoints, unsupported and unknown domains, and non-finite values.
- A shared status appears in photon pairs and the laser bench with matching meanings; legacy wavelength/phase matching test fixtures still agree.
- A matching-temperature result does not claim specimen calibration or measured uncertainty. A conversion number does not claim a prediction for real equipment.
- Test the visible warning under both themes and in full labs and embeds. Only show a numeric uncertainty if its provenance and applicability are explicitly established.

## Milestone B: a common finite field representation (#159)

A finite comb can be taught with a list of labelled teeth carrying prescribed complex amplitudes, a common repetition frequency and an offset frequency. Keep the representation separate from the mode-locked source and the crystal conversion model. Start with dimensionless illustrative teeth rather than experimental settings. The model should state its normalisation, phase reference and finite spectral support. Do not reinterpret a power fraction from `double()` as a complex field. Distinguish an independent classical coherent-field illustration from SPDC pair amplitudes and probabilities.

For f–2f, the detector teaching example may take two prescribed finite complex fields and count their overlapping frequency differences. The example should make phase cancellation observable even where powers agree. The existing pinned [ideal finite-comb Lean reference](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/3603d053860821ed564aeabb8c94f35b1bc62116/PhyslibQuantumOptics/FrequencyComb/Detection.lean#L104-L133) is a mathematical reference for those inputs, not a proof of optical propagation. Until a propagation model is separately validated, the broadened spectrum, converted fields and their phases are prescribed in the illustration.

Acceptance:
- Frequency labels and finite support agree with simple symbolic examples; shifting a common phase reference preserves observable beat magnitudes.
- Prescribed overlap with equal phases versus opposite phases illustrates reinforcement versus cancellation at identical displayed powers; disjoint support gives no selected overlap. Cancellation at one frequency is not absence of every beat.
- Show amplitude and phase conventions in the guide. Different classical coherent fields and quantum pair statistics remain different data types.
- Keep SPDC existing presets and exported results unchanged. Sum/difference-frequency concepts can be introduced as labelled educational relations of energy conservation, without pretending to model broadband field conversion.
- Add a pure JS test suite before wiring any of this into a shared lab view. Consider multi-language parity only after a stable public interface and independently verified models exist.

## Milestone C: time-domain illustration (#174)

The present bench models average amplification; it cannot supply the evolution of a strong pulse's shape, spectrum or phase. The existing standalone `Amplify light` lab is the natural place to illustrate finite stored excitation. Keep that existing model and its checked scope. A separate generic, normalised teaching example may contrast an ideal fixed gain with a finite reservoir: the latter has a decreasing store and a different illustrative envelope. Explicitly label what is normalised, prescribed, and left out.

Acceptance: independent fixtures for no input, unchanged store in the absence of interactions, a fixed-gain illustration, non-negative store, conservation of its count in the ideal closed example, and deterministic repeatability. No numerical comparison with a particular fibre, no suggested operating parameters, and no inferred spectrum from a scalar gain.

## Milestone D: history and competing states (#175, #176)

Treat these as two educational questions rather than tuning real diode or crystal laser behaviour. The current laser model picks one mode, and its guide admits the limitation. A separate generic competing-state illustration may compare memoryless state selection with history dependence, and mutually competing populations with independently available populations. Use labelled, dimensionless example states, not actual device geometries, cross-sections, gains or fitted scan behaviour. Do not imply that a history-dependent toy model predicts a real mode-hop distance, or that multiple displayed neighbouring frequencies establish a measured spectrum or its conversion efficiency.

Acceptance: the memoryless example is path-independent for identical current inputs; the deliberately history-dependent example can reach different states after different illustrative paths; frozen inputs and a reset are deterministic; no negative population is displayed. A multimode illustration must distinguish displayed candidate modes from actual occupied modes and retain labels for unmodelled effects. A change in illustrative power or line width is not a validated conversion improvement.

## Integration and release

1. Documentation and model-status design review (#159, #172, #173).
2. Model-status unit tests and both lab views; independent check that all prior crystal tests pass, including out-of-range examples. Finish before adding new physics representations.
3. Finite comb/beat educational model, with fixtures using only prescribed synthetic fields. After review, connect the view and guide; keep broadening explicitly illustrative.
4. Separate optional generic amplification and competing-state teaching views; review each without mixing actual device models into the work. The research extensions in #172–176 remain open until their original claims have evidence, not merely until the guide is clearer.

For a change to shared JS, regenerate `dist/` as instructed in AGENTS.md. Run `tests/js/crystals.test.mjs`, `tests/js/demos/laser*.test.mjs`, the SPDC lab tests and shared kit/gallery checks. Existing mathematical checks are valuable but do not prove equivalence to an uncharacterised experimental system. Keep the scope and verification of every model explicit in the guides.

References already in the repository: [Photon pairs](../spdc.md#the-crystals), [Build a laser](../laser.md#against-real-lasers), [Amplify light](../laser-amplifier.md), [proofs](../proofs.md). Their cited primary studies are provenance for the current comparisons; this note introduces no new material data.
