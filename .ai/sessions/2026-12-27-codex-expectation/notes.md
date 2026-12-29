# Error and work in `density.expect`

`Expectation.lean` follows the two nested loops in `js/qmkit.js`. The vector branch applies for a state of length greater than one. A single entry takes the matrix branch. The counts include adding the first term to zero and exclude input checks, indexing and conjugation. Other implementations can order their products differently.

The reference values are `Plain.expectState` and the trace of a product. Both bounds allow errors in the supplied inputs and a residual for each complex operation on its computed operands. In particular the residual of an addition depends on the running total. The uniform bound for a state uses sums of absolute amplitudes and absolute error bounds. This argument is independent of the choice of arithmetic. The public API is unchanged.

`ExpectationRoundoff.lean` uses `Levels.Rounds` for each real operation and assumes finite results. The relation `Adds` keeps the row order and the dependence on the running total. The coefficient of the sum of moduli is at most `4u(n²+2)` for the matrix or `4u(n²+4)` for the state, provided that expression is at most one. Underflow has its own term. In the state branch an entry of the observable can amplify the absolute error of the first product. There is no division by the expectation, which can vanish.

## Checks

Both modules compiled with warnings treated as errors. Lean checked 51 declarations in these modules using only the standard axioms. With exact scalar rounding, separate Lean examples recovered the trace and state expectation for arbitrary dimensions. On main at `f33b0c1b` plus this change alone, the build passed 7,484 jobs and the audit checked 11,268 declarations with only the standard axioms. The full build together with the adaptive integration and area theorems passed 7,488 jobs. The audit checked 11,303 declarations with only the standard axioms. The documentation coverage check passed.

With the pinned Rust compiler and fresh bindings the strict comparison reported 1,244 cases and no differences outside tolerance. The JavaScript and WebAssembly suite passed all 108 tests. The Python and Rust suite passed 4,213 with the usual skip for superposing a centred well on the Rust track. The new comparison in `lean/bridge/expectation_roundoff.py` checks both precision bounds in 36 JavaScript evaluations. It compares squared errors exactly and rounds moduli on the right down. It includes a half-subnormal, cancellation to an exact zero and underflow followed by a large multiplier.

A separate sample with seed 20261227 compared 60 matrix and 50 vector calls to JavaScript with the row-by-row evaluation at sizes 1, 2, 3, 4, 7 and 10. Both components agreed exactly. The error bounds held for the sample with exact rational reference values and 80-digit arithmetic for the norms. This sample checks the correspondence with the code. The proofs are about the Lean definitions.

To repeat the checks from the repository root with both bindings built, run

```sh
(cd lean && lake build && lake env lean scripts/CheckAxioms.lean)
python3 -B lean/bridge/coverage.py
python3 -B lean/bridge/expectation_roundoff.py
QMKIT_STRICT=1 python3 -B lean/bridge/compare.py
QMKIT_STRICT=1 node tests/js/library.test.mjs
QMKIT_STRICT=1 python3 -m pytest -q tests/python
```
