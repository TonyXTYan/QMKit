# Handoff for vortex tracking and observation budgets

On 26 December 2026, [#201](https://github.com/TonyXTYan/QMKit/pull/201) was a draft on `fluid/tracking-budget`, based on [#197](https://github.com/TonyXTYan/QMKit/pull/197). Start from the remote head of #201. Once #197 lands, check the base of #201 and compare its diff with `main` before merging. Keep the five implementations of `worldlines`, `nearest` and `next_gap` in step with the [API](../../../spec/api.md).

## Where to resume

- **Matching.** [FluidStream](../../../lean/QMKitChecks/FluidStream.lean) connects the scan to the dense rule. When changing it, check ties in both directions, the inclusive radius and the order of the returned pairs. The `mn` lower bound in `FluidQuery.optimal` concerns arbitrary pair queries. Access to coordinates changes the model.
- **Resolution.** [FluidResolution](../../../lean/QMKitChecks/FluidResolution.lean) balances the curvature error terms `Mh²/12` and `4η/h²`. The sharp bound concerns nine readings. A velocity estimate also needs a well-conditioned response model. This curvature bound alone cannot locate a zero.
- **Allocation.** [FluidAllocation](../../../lean/QMKitChecks/FluidAllocation.lean) chooses gap orders from supplied additive scores. Extra pictures can lower a score, so preserve the linear threshold scan. The rolling storage count excludes witnesses. The online `next_gap` rule sees only the current preference and remaining counts.

## What passed

At `bd9cc8db`, the [tests](https://github.com/TonyXTYan/QMKit/actions/runs/52002108629) and [proofs](https://github.com/TonyXTYan/QMKit/actions/runs/52002108568) passed. The full audit reported `checked 13033 declarations; standard axioms only: true`. From `lean/`, with NumPy installed, run the following checks after changing these proofs.

```sh
lake build
lake env lean scripts/CheckAxioms.lean
lake env python3 bridge/check_nearest_scan.py
lake env python3 bridge/check_resolution.py
lake env python3 bridge/check_allocation.py
lake env python3 bridge/check_schedule.py
```

## Check both libraries together

[TrackingBudgetBridge.lean](TrackingBudgetBridge.lean) is a standalone check against [physlib_ColdAtoms #101](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/101). It sits outside both Lake targets. With both PRs checked out side by side as `QMKit` and `physlib_ColdAtoms`, run from their parent directory using Lean 4.36.0.

```sh
qm="$PWD/QMKit"
(cd "$qm/lean" && lake build QMKitChecks.FluidStream QMKitChecks.FluidAllocation)
cd physlib_ColdAtoms
lake build PhyslibColdAtoms.Simulation.TrackingBudget
LEAN_PATH="$qm/lean/.lake/build/lib/lean" lake env lean \
  "$qm/.ai/sessions/2026-12-26-codex-tracking-budget/TrackingBudgetBridge.lean"
```

Both `uniform` and `allocated` should print only `propext`, `Classical.choice` and `Quot.sound`. The first checks the minimum uniform count for the strict tests. The second follows the optimiser's actual schedule. Both require one certified detection per persistent identity. Measure rival spacing after periodic wrapping, even when a planar position bound is available.
