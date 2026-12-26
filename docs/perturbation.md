# Perturbation theory

In [the lab](https://tonyxtyan.github.io/QMKit/demo/perturbation/) a system whose states are known gets a small change, and the change is turned up. Beside the exact levels run those of perturbation theory: the first order, the second, and any other up to the 30th. This page derives them, says how far they can be trusted, and shows `perturb`, the part of the library that works them out. The lab writes the Hamiltonian, the state and the energy under the picture with their numbers, which follow the strength and the settings, and its chart Equations has them in full, with the first rows of the matrix.

```python
import numpy as np
import qmkit as qm
```

```js
import { matrix, perturb } from "./qmkit.js";
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

## A small change

`perturb`

Say that $H_0$ has the levels $E_n$ and the states $|n\rangle$, and that $H = H_0 + \lambda V$ with a number $\lambda$, the strength. Write a level and its state as series in $\lambda$ and compare the powers in $H|\psi\rangle = E|\psi\rangle$. With $V_{kn} = \langle k|V|n\rangle$, as long as no other level is equal to $E_n$,

```math
E = E_n + \lambda V_{nn} + \lambda^2\sum_{k\ne n}\frac{|V_{kn}|^2}{E_n - E_k} + \dots,\qquad
|\psi\rangle = |n\rangle + \lambda\sum_{k\ne n}\frac{V_{kn}}{E_n - E_k}\,|k\rangle + \dots
```

The first order is the mean of the change in the old state. The second comes from the other states that the change mixes in: each pushes the level away from its own, and more so the nearer it is. So the lowest level always goes down in the second order. The first order alone is never below the exact lowest level, because it is the mean of $H$ in some state.

```python
H0 = np.diag([0.0, 1.0, 3.0])
V = np.array([[0, 0.5, 0.2], [0.5, 0, 0.4], [0.2, 0.4, 0]])

series = qm.perturb.expand(H0, V, level=0, order=12)
series.energies[:4]                            # [0, 0, -0.2633, 0.02667]
series.at(0.5, order=2)["values"][0]           # -0.06583
series.at(0.5)["values"][0]                    # -0.05989
qm.matrix.eigh(H0 + 0.5 * V)["values"][0]      # -0.05989  the exact level

qm.perturb.mixing(H0, V, level=0)["parts"]     # [-0.25, -0.01333]  what each state adds to the second order
```

```js
const H0 = [0, 0, 0, 0, 1, 0, 0, 0, 3];
const V = [0, 0.5, 0.2, 0.5, 0, 0.4, 0.2, 0.4, 0];

const series = perturb.expand(H0, V, { level: 0, order: 12 });
series.energies.slice(0, 4);                   // [0, 0, -0.2633, 0.02667]
series.at(0.5, { order: 2 }).values[0];        // -0.06583
series.at(0.5).values[0];                      // -0.05989
matrix.eigh(H0.map((e, i) => e + 0.5 * V[i])).values[0]; // -0.05989  the exact level

perturb.mixing(H0, V, { level: 0 }).parts;     // [-0.25, -0.01333]  what each state adds to the second order
```

```julia
H0 = [0 0 0; 0 1 0; 0 0 3.0]
V = [0 0.5 0.2; 0.5 0 0.4; 0.2 0.4 0]

series = qm.Perturb.expand(H0, V, 1; order = 12)       # levels count from 1 here
series.energies[1:4]                                   # [0, 0, -0.2633, 0.02667]
qm.at(series, 0.5; order = 2).values[1]                # -0.06583
qm.at(series, 0.5).values[1]                           # -0.05989
qm.Matrix.eigh(H0 + 0.5V).values[1]                    # -0.05989  the exact level

qm.Perturb.mixing(H0, V, 1).parts                      # [-0.25, -0.01333]  what each state adds to the second order
```

```wl
h0 = DiagonalMatrix[{0, 1, 3}];
v = {{0, 1/2, 1/5}, {1/2, 0, 2/5}, {1/5, 2/5, 0}};

series = PerturbExpand[h0, v, 1, 12];                  (* levels count from 1 here *)
Take[series["energies"], 4]                            (* {0, 0, -0.2633, 0.02667} *)
series["at", 1/2, 2]["values"][[1]]                    (* -0.06583 *)
series["at", 1/2]["values"][[1]]                       (* -0.05989 *)
MatrixEigh[N[h0 + v/2]]["values"][[1]]                 (* -0.05989  the exact level *)

PerturbMixing[h0, v, 1]["parts"]                       (* {-0.25, -0.01333}  what each state adds to the second order *)
```

## Any order

The higher orders are long sums if they are written out, and short if one lets them build on each other. Take a group of one or more levels together, and let the columns of $\Omega$ be the states that grow out of them, each scaled so that it has the weight 1 in its old state and none in the others of the group. Then $H\Omega = \Omega a$ with a small matrix $a$. With $`\Omega = \sum_k\lambda^k\Omega_k`$ and $`a = \sum_k\lambda^ka_k`$ this says

```math
a_k = P V\Omega_{k-1},\qquad
(\Omega_k)_{ij} = \frac{\big(V\Omega_{k-1} - \sum_{m=1}^{k-1}\Omega_ma_{k-m}\big)_{ij}}{E_j - E_i},
```

where $P$ picks the rows of the group, $j$ is in it and $i$ is not. That is the recursion of Bloch, and `expand` does it up to any order below 200.

The columns of $\Omega$ are not at right angles, and $a$ is not Hermitian. Both are put right by $x = \sqrt{\Omega^\dagger\Omega}$, whose series follows in the same way: $U = \Omega x^{-1}$ has columns at right angles and of length 1, and $h = xax^{-1}$ is Hermitian, in every order. `series.h` and `series.states` have the coefficients of $h$ and $U$. For a single level $h$ is just its energy.

## Equal levels

Where levels of $H_0$ are equal, no one of their states is the right one to start from, and the sums above would divide by zero. The change itself decides: the right mixtures are the eigenstates of $V$ among the equal levels. `expand` takes such levels together by itself, and `at` then gives a value and a state for each of them.

```python
H0 = np.diag([1.0, 1.0, 2.0])
V = np.array([[0, 0.2, 0.3], [0.2, 0, 0.1], [0.3, 0.1, 0]])

pair = qm.perturb.expand(H0, V, level=0, order=4)
pair.levels                                    # [0, 1]
pair.at(0.5)["values"]                         # [0.895, 1.0788]
qm.matrix.eigh(H0 + 0.5 * V)["values"][:2]     # [0.895, 1.0789]
```

```js
const equal = perturb.expand([1, 0, 0, 0, 1, 0, 0, 0, 2], [0, 0.2, 0.3, 0.2, 0, 0.1, 0.3, 0.1, 0], { level: 0, order: 4 });
equal.levels;                                  // [0, 1]
equal.at(0.5).values;                          // [0.895, 1.0788]
```

```julia
H0 = [1 0 0; 0 1 0; 0 0 2.0]
V = [0 0.2 0.3; 0.2 0 0.1; 0.3 0.1 0]

pair = qm.Perturb.expand(H0, V, 1; order = 4)
pair.levels                                            # [1, 2]
qm.at(pair, 0.5).values                                # [0.895, 1.0788]
qm.Matrix.eigh(H0 + 0.5V).values[1:2]                  # [0.895, 1.0789]
```

```wl
pair = PerturbExpand[DiagonalMatrix[{1, 1, 2}], {{0, 1/5, 3/10}, {1/5, 0, 1/10}, {3/10, 1/10, 0}}, 1, 4];
pair["levels"]                                         (* {1, 2} *)
pair["at", 1/2]["values"]                              (* {0.895, 1.0788} *)
```

Levels that are nearly equal make the series fail early, since it divides by their distance. `within` takes all levels up to that far from the chosen one into the group as well. They are then mixed exactly, and only the others are left to the series. In the lab's square box, 3% longer one way, the second level alone has a series that works up to a strength of 1.3. With its neighbour it works up to 7.4.

Among equal levels `h` and `states` are in the basis that `matrix.eigh` gives for $H_0$, which is one of many. What `at` gives does not depend on it.

## How far it reaches

A series in $\lambda$ works inside a circle in the plane of complex $\lambda$, and the circle ends at the nearest point where the level meets another one from outside the group. There the two change places like the two values of a square root, which no power series can follow. On the real axis levels mostly keep apart, so the point that spoils the series is one that no experiment can visit. For levels taken together there is a second way to stop: $h$ and the states are made from $`(\Omega^\dagger\Omega)^{-1/2}`$, and that can fail nearer to 0 than any meeting.

For two levels it can be seen in the formula. With $E = 0$ and $1$, a coupling $\lambda v$ and the upper level moved by $\lambda b$,

```math
E_\mp = \tfrac12\Big(1 + \lambda b \mp \sqrt{(1 + \lambda b)^2 + 4\lambda^2v^2}\Big),
```

and the root is zero at $\lambda = -1/(b \pm 2iv)$. So the series works for $|\lambda| < 1/\sqrt{b^2 + 4v^2}$ and for no larger strength, although the exact levels do nothing special there.

In general `radius` reads the place off the coefficients. Near a square root the $k$-th of them goes as $k^{-3/2}\cos(k\varphi + \delta)/r^k$ (Darboux), with the nearest points at $`r\,e^{\pm i\varphi}`$. Two neighbours then fix the next by a rule with two unknown numbers, which are fitted to the last half of the coefficients. This is an estimate. Its `error` is how far it moves when the last sixth of the coefficients is left out.

For levels taken together, `energies` is the sum of their energies, and there what stops one level can cancel what stops another. So give `radius` each entry of `h` in turn, and take the smallest result, as the lab does.

```python
two = qm.perturb.expand(np.diag([0.0, 1.0]), np.array([[0, 0.5], [0.5, 0]]), level=0, order=40)
qm.perturb.radius(two.energies)["radius"]      # 1.0003  exactly: 1
qm.perturb.radius(two.energies)["angle"]       # 1.5708  the two levels meet at ±i
```

```js
const two = perturb.expand([0, 0, 0, 1], [0, 0.5, 0.5, 0], { level: 0, order: 40 });
perturb.radius(two.energies).radius;           // 1.0003  exactly: 1
```

```julia
two = qm.Perturb.expand([0 0; 0 1.0], [0 0.5; 0.5 0], 1; order = 40)
qm.Perturb.radius(two.energies).radius                 # 1.0003  exactly: 1
```

```wl
two = PerturbExpand[N[{{0, 0}, {0, 1}}], {{0, 1/2}, {1/2, 0}}, 1, 40];
PerturbRadius[two["energies"]]["radius"]               (* 1.0003  exactly: 1 *)
```

A matrix always has a circle of some size. A particle need not. For $H = \tfrac12p^2 + \tfrac12x^2 + \lambda x^4$ a negative $\lambda$, however small, turns the well over far out, and nothing is bound. A series that worked for small positive $\lambda$ would work for small negative ones too, so it works for none. The lowest level is

```math
E = \tfrac12 + \tfrac34\lambda - \tfrac{21}{8}\lambda^2 + \tfrac{333}{16}\lambda^3 - \tfrac{30885}{128}\lambda^4 + \dots
```

with terms that grow like $`3^k\,k!`$ (Bender and Wu, 1969). The first few still come closer to the exact level if $\lambda$ is small, and the best place to stop is before the smallest term. In the lab, at $\lambda = 0.02$ the 17th order is within $3\cdot10^{-8}$, and the 30th is a hundred times worse. The lab's table of 72 states is a matrix, whose own series does have a small circle. Up to the 30th order its energies are those of the oscillator, since $x^4$ climbs only four steps at a time and has to come back down, and those are what the lab shows.

## The lab

- **Box:** energies are in $E_1 = \pi^2\hbar^2/2mL^2$, its lowest level, so that the levels are $n^2$. The changes are $2x/L - 1$, a bump or a dip of height 1, $(2x/L - 1)^4$, or a line drawn by hand between 41 points.
- **Oscillator:** $\hbar = m = \omega = 1$. The tilt is $x$, and $x^4$ is itself. A tilt moves the well aside and lowers it by $\lambda^2/2$, so its series ends after two orders.
- **Square box:** a box of $E_1(a^2 + b^2)$, and a bump that can be dragged. Its levels $(1, 2)$ and $(2, 1)$ are equal until one side is made longer.
- **Two levels, and your own matrix:** what is typed in is all there is.

**The exact answer** is $H$ in a table of the lowest 40 states, or as many as "Known states in the table" says, 72 for $x^4$ on the oscillator and 36 for the square, diagonalised at each strength. The integrals are sums over 400 places. A second method runs beside it: for the box and the oscillator [`solve1d.eigen`](states.md) on two grids, of 499 and 999 points, whose errors in the square of the distance cancel between them. The lab shows how far the two are apart in the level that is followed, at the greatest strength.

| System and change | How far apart |
|---|---|
| Box: tilt, bump, dip, $x^4$ | $10^{-9}$ to $3\cdot10^{-6}$, from the 1st level to the 8th |
| Oscillator: tilt, bump, dip, $x^4$ | $10^{-9}$ to $10^{-5}$ |
| Either, drawn by hand, with its corners | up to $2\cdot10^{-4}$ |
| Square: bump or saddle, against a table of 90 states | $2\cdot10^{-5}$ to $10^{-3}$ |
| Square: tilt or dip | $2\cdot10^{-4}$ to $6\cdot10^{-3}$ |
| Square: a narrow dip, at half as much again | up to about 0.1 |

How far a grid's own levels can be from the true ones is [proved](accuracy.md). The orders and the exact levels come from one table, so the errors of the orders in the lab are free of all this.

## Checks

- **By another way:** the 82 reference values for `perturb` come from integrals around a circle in the complex plane, in high precision, and not from the recursion. Every language is held against them.
- **Textbooks:** the coefficients of $x^4$ above, those of the two-level formula, and $`-\frac{15-\pi^2}{24\pi^4}\frac{mF^2L^4}{\hbar^2}`$ for a force $F$ on a particle in a box, derived again in SymPy.
- **In Lean:** that the recursion solves the equation in every power of $\lambda$, that a sum up to the order $N$ is off by $|\lambda|^{N+1}$ at most times a constant while $\lambda$ is small, the first two orders, and where two levels meet. [The proofs](proofs.md#perturbation-theory) say exactly what.

## What is left out

- **Changes that leave nothing bound:** $x^3$ on an oscillator, or an atom in an electric field. Their series exist, but the levels that they belong to leak away, and there is no exact level to compare with.
- **Changes that come and go in time:** the chance to be carried from one state to another, and the golden rule. [`levels.evolve`](small-systems.md#levels-that-change) works out such a change exactly.
- **Better ways to add up a series:** Padé's fractions and Borel's sums give good numbers where the plain sum fails, for $x^4$ too.
