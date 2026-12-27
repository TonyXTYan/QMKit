# Adaptive integration and tangent area

On `proofs/adaptive-ode` from `f33b0c1b`, the two new Lean modules contain mathematical error bounds in exact arithmetic. No public API changed. The accepted-step bound in `AdaptiveODE` excludes obtaining local certificates. The time bracket requires a positive lower slope and a sample error valid throughout the bracket. A sign test on uncertain endpoint data alone is insufficient. `HamiltonianVariation` treats a single canonical pair. The two columns must use the same Hessian. Its area bound uses increment residuals, with the step factor already included.

Both modules compiled with warnings treated as errors. The audit scoped to their imports reported `checked 35 declarations; standard axioms only: true`. The coverage script passed. For a full integration check run these commands from `lean/`.

```sh
lake build
lake env lean scripts/CheckAxioms.lean
python3 -B bridge/coverage.py
```
