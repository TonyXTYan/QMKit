# Conventions

Position is `x`, and the infinite well has width `L` on `0 < x < L`, as in Griffiths. Geometry is always explicit in the API, so a textbook that
puts the well on `−L/2 < x < L/2` maps to a shifted `x`, not to different functions. [`conventions`](api.md#conventions) does that and other translations, and
[Units, errors and conventions](../docs/units.md#conventions) explains them.

## 1. Units

Constructors take plain numbers. A unit system is only a bundle of constants to pass in:

```python
u = qm.units.EV_NM_FS
well = qm.wells.infinite(L=1.0, m=u.m_e, hbar=u.hbar)   # an electron in a 1 nm box, energies in eV
```

`NATURAL` sets `ħ = m = 1`. Results carry whatever units the inputs had. [`units`](api.md#units) has more systems, each of which names in `ones` what it sets to 1, and converts between them.

## 2. Grids

* **Periodic:** `n` points, `dx = length/n`, the last point one step short of the far end.
* **Dirichlet:** `n` interior points; the walls are not stored and `ψ` is zero there.

The momentum axis of a periodic grid is the FFT's own: `dk = 2π/length`, ascending, with `k = 0` at index
`floor(n/2)`. Never `linspace(−π/dx, π/dx, n)`, whose spacing is wrong by `n/(n−1)`.

## 3. Fourier transform

Symmetric, in `k`, with the minus sign forward:

$$
\phi(k) = \frac{1}{\sqrt{2\pi}}\int \psi(x)\,e^{-ikx}\,dx, \qquad \psi(x) = \frac{1}{\sqrt{2\pi}}\int \phi(k)\,e^{+ikx}\,dk
$$

The momentum form is `ψ̃(p) = φ(p/ħ)/√ħ`. On a grid, `φ(k_m) = (dx/√(2π)) Σ_j ψ_j e^{−ik_m x_j}`, so
`Σ|φ|²dk = Σ|ψ|²dx` holds exactly.

## 4. Wells, barriers, steps

| Object | Region | Potential | Width |
|---|---|---|---|
| Infinite well | `0 < x < L` | 0 inside, ∞ outside | `L` |
| Finite well | `−a < x < a` | `−V0` inside, 0 outside (rim at `E = 0`) | `2a` |
| Barrier | `0 < x < a` | `+V0` inside, 0 outside | `a` |
| Step | `x > 0` | `V0` | |

Finite well: `l = √(2m(E+V0))/ħ` inside, `κ = √(−2mE)/ħ` outside, `γ = la`, `γ₀ = (a/ħ)√(2mV0)`. Barrier:
`β = √(2m(V0−E))/ħ`. One decay letter is used in both (the API calls it `kappa` in the well and `beta` only in
`T_wide`'s formula).

`T` and `R` are flux ratios. For a barrier or a well the potential is the same on both sides, so they reduce to
`|t|²` and `|r|²`; for a step, `T = (k₂/k₁)|t|²`.

## 5. Time dependence and packets

Every stationary state carries `e^{−iEt/ħ}`. The free Gaussian packet is

$$
\psi(x, t) = \frac{\sigma_0^{1/2}}{(2\pi)^{1/4}\,s} \exp\left[ik_0(x - x_0) - \frac{i\hbar k_0^2 t}{2m} - \frac{(x - x_0 - \hbar k_0t/m)^2}{4s^2}\right], \qquad s^2 = \sigma_0^2 + \frac{i\hbar t}{2m}
$$

with $s$ the principal square root. At `t = 0` it is `(2πσ₀²)^{−1/4} e^{−(x−x₀)²/4σ₀²} e^{ik₀(x−x₀)}` and its
transform is `(2σ₀²/π)^{1/4} e^{−σ₀²(k−k₀)²} e^{−ikx₀}`. Both are [proved in Lean](../docs/proofs.md#the-free-packet).

## 6. Spread

`σ` is the standard deviation of a density everywhere in the API (`sigma_x`, `sigma_p`, `sigma(t)`, `sigma_k`).
