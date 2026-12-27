# One damped sound mode

`fluid.damped_mode` takes the continuous linear equation already used by `FluidLoop.Sound` and follows it in energy coordinates. All tracks solve the implicit midpoint equations by eliminating one unknown. The denominator stays positive, including at critical damping. Summing the midpoint losses avoids cancellation when subtracting nearly equal endpoint energies. A very stiff mode can take much too long to die even though the discrete energy never increases. The guide gives the limiting example and a sufficient step count.

The [Lean module](../../../lean/QMKitChecks/DampedMode.lean) proves the state and loss bounds from the differential equations, including the bound on third derivatives. The trace bound accepts an absolute residual for each step and makes no assumption on the rounding model. The Python tests measure these residuals as exact fractions and compare with exact iterates. The operation count is for the scalar formulas in the model. It omits input checks and loop control.

## Integration

- The 15 new oracle rows use matrix powers at 40 decimal digits and loss from the endpoints. The convergence tests instead use the continuous solutions with the repeated-root limit at critical damping.
- The two Rust bindings use fluid operation 20. The WebAssembly loader and core use ABI 21 because 19 and 20 are already in use on branches for other fluid changes. If those branches merge, assign a fresh number to the combined layout and regenerate both bundles.
- The arithmetic bounds use real numbers. Extreme products can underflow. No error bound is claimed for rounding a particular implementation or for the nonlinear gas.

## Checks

The full Lean build and audit covered 11,280 declarations with only the standard axioms. All 1,264 bridge cases passed. The Python suite with the Rust binding passed 4,255 tests with one existing skip. Both JavaScript tracks passed all 110 tests and the Rust workspace passed 29. Independent regeneration matched all 1,846 reference rows byte for byte.

All 3,394 Julia tests passed on the final code, including the examples and device checks. The nine device tests also passed separately. I ran the unmodified `julia/test/runtests.jl` with the project and manifest from the package test environment. I used `--compiled-modules=existing --startup-file=no --check-bounds=yes -O1`, set `POCL_CACHE_DIR` to a writable directory and set `POCL_MAX_PTHREAD_COUNT=1`. This run superseded one started before the input checks changed.

## Repeat

With the dependencies in `AGENTS.md`, run these from the repository root.

```sh
(cd lean && lake build && lake env lean scripts/CheckAxioms.lean)
tools/check_all.sh reference library julia
node tools/bundle.mjs --check
```

The Wolfram package needs a licensed runtime for `tools/check_all.sh wolfram`. It was unavailable here. The fixture comparison `python3 wolfram/Tests/python.py --check` passed and checks the saved Python values only.
