# Gauge theories by the list

Choose a gauge group, fermions and scalars. `js/gauge.js` says whether such a universe can exist as a quantum theory, and how its forces change with energy. The group can be any product of simple groups and U(1)s, and the fields can be in any of its representations. Apart from the running itself everything is exact, in fractions.

It is the first part of a lab in which you make a universe of your own. The lab is not there yet. The module works without it, in Node or on a page, and needs nothing else:

```js
import { alike, anomalies, beta, crossing, representation, run, theory } from "./js/gauge.js";

const sm = theory({
  name: "Standard Model",
  group: { colour: "SU(3)", weak: "SU(2)", Y: "U(1)" },
  fermions: {
    q: { colour: "3", weak: "2", Y: "1/6", copies: 3 },
    u: { colour: "3bar", Y: "-2/3", copies: 3 },
    d: { colour: "3bar", Y: "1/3", copies: 3 },
    l: { weak: "2", Y: "-1/2", copies: 3 },
    e: { Y: 1, copies: 3 },
  },
  scalars: { H: { weak: "2", Y: "1/2" } },
});
anomalies(sm).free;                     // true
String(beta(sm).simple.colour);         // "-7"
String(beta(sm).simple.weak);           // "-19/6"
String(beta(sm).abelian.Y.Y);           // "41/6"
String(alike(sm).scales.Y);             // "3/5"
```

It is in JavaScript only and stands beside the library: Python, Rust, Julia and Wolfram do not have it.

## Writing down a theory

The plain object above is also the file: `JSON.stringify` it, and `theory` reads it back. [`tests/reference/gauge.json`](../tests/reference/gauge.json) has 21 of them, from SU(5) to E₆.

- **`group`** gives each factor a name of your own. Simple groups are `SU(n)`, `SO(n)`, `Sp(2n)`, `G2`, `F4`, `E6`, `E7` and `E8`. All that is worked out here depends on the Lie algebra alone, so a name stands for the largest group that has it, as is usual in particle physics. `SO(10)` has the spinor 16, which strictly belongs to Spin(10), a name that works too.
- **`fermions`** are Weyl spinors, all left-handed. A right-handed one is the antiparticle of a left-handed one: write `hand: "right"`, and the module turns it round. So `u: { colour: "3", Y: "2/3", hand: "right" }` is the `u` above.
- **`scalars`** are complex, or `real: true` if their representation allows that.
- **A representation** is its number of states, `"10"` or `"10bar"`, or `"adj"`, or its Dynkin labels, `[0, 1, 0, 0]`. If a number fits more than one, the module says which there are and does not guess. A factor that isn't named is a singlet, or the charge 0.
- **A charge** is a whole number or a string such as `"1/6"`. The number `0.1666` is refused.
- **`copies`** is for generations. **`mass`** means that a field counts only above that scale. The module refuses a mass that the symmetry forbids: a fermion needs a partner in the conjugate representation, unless its own is real.

## Can it exist?

A symmetry of the classical equations can fail in the quantum theory. For a gauge symmetry that is fatal, because the bosons then have more states than they should and probabilities no longer add up. The failure sits in triangle diagrams with one fermion going round and a boson at each corner, and it is proportional to

```math
\mathrm{tr}\,X\{Y, Z\}
```

over all left-handed fermions, for the generators $X$, $Y$ and $Z$ of the three bosons. All of these have to be 0. So does $`\mathrm{tr}\,X`$, for one boson and two gravitons.

A field with charges under several groups has a state for each choice of a state in each. Its generators act on one group at a time, so the trace falls apart, and most of the pieces are 0 because a simple group's generators have no trace. These are left, each as a sum over states:

| `kind` | Bosons | Has to be 0 |
|---|---|---|
| `cubic` | three of one SU($n$), $n > 2$ | $\sum A$ |
| `mixed` | two of a simple group, one of a U(1) | $`\sum T\,q`$ |
| `charges` | three of U(1)s | $`\sum q\,q'\,q''`$ |
| `gravity` | one of a U(1), two gravitons | $\sum q$ |
| `global` | (Witten's) | $\sum 2T$ over SU(2) or Sp($2n$) has to be **even** |

[It is proved](proofs.md#gauge-theories) that the first four are 0 exactly if every triangle is, for any number of factors. The last one is of another kind. It says that a universe with an odd number of SU(2) doublets has no meaning, though no triangle shows it (Witten, 1982).

```js
const { conditions } = anomalies(sm);
conditions.length;                                      // 6
const y3 = conditions.find((c) => c.kind === "charges");
y3.shares.map((s) => `${s.field}: ${s.value}`);         // ["q: 1/12", "u: -8/3", "d: 1/3", "l: -3/4", "e: 3"]
```

`shares` says what each field brings to a sum. The quarks alone don't balance and neither do the leptons alone. This is why the hydrogen atom is neutral: with the usual colours and weak charges, a generation is free of anomalies only with the hypercharges of the Standard Model, up to one overall factor and up to which antiquark is called $u$.

### $T$ and $A$

Every representation has an index $T$ and a cubic index $A$, by $`\mathrm{tr}\,t^at^b = T\delta^{ab}`$ and $`\mathrm{tr}\,t^a\{t^b, t^c\} = \tfrac12A\,d^{abc}`$. The $n$ of SU($n$) has $T = \tfrac12$ and $A = 1$. From the highest weight $\lambda$, half the sum of the positive roots $\rho$, and Weyl's formula for the dimension:

```math
T = \frac{\dim R}{\dim G}\,\frac{(\lambda, \lambda + 2\rho)}{2},\qquad
A = \dim R\;\frac{\sum_i(\ell_i - \bar\ell)^3}{n\sum_i(\ell_i - \bar\ell)^3\big|_{\text{for the } n}} .
```

Here $\ell_i$ is the $i$-th row of the Young diagram plus $n - i$, and $\bar\ell$ their mean. That $A$ takes this form follows because an invariant of the third order depends on $\lambda + \rho$ alone and changes sign under conjugation.

```js
const ten = representation("SU(5)", "10");
[ten.dim, ten.index, ten.cubic].map(String);                 // ["10", "3/2", "1"]
String(representation("SU(5)", "5bar").cubic);               // "-1"
```

That is all there is to SU(5) being free of anomalies: $-1 + 1 = 0$.

## How strong are its forces?

Empty space is not empty, and what is in it screens a charge or does the opposite. So a coupling depends on the scale $\mu$ at which it is measured. To one loop

```math
\frac{dg}{d\ln\mu} = \frac{b\,g^3}{16\pi^2},\qquad
b = -\tfrac{11}{3}\,T_\text{adj} + \tfrac23\sum_\text{Weyl fermions}T + \tfrac13\sum_\text{complex scalars}T .
```

The three numbers have one origin. Put the empty space into a magnetic field. A massless particle of charge 1 and helicity $h$ then has the energies $E^2 = p^2 + B(2k + 1 - 2h)$. Its orbits screen and its spin does the opposite, and in the energy of empty space the sum goes as $(-1)^{2h}\big(2h^2 - \tfrac16\big)B^2$. For the two helicities of a gluon the spin wins: $-\tfrac{11}{3}$. For a scalar there is no spin, and $\tfrac16$ for each state is left (Nielsen, 1981).

For $\alpha = g^2/4\pi$ it follows that $1/\alpha$ is a straight line in $\ln\mu$ with the slope $-b/2\pi$, up to the next mass, where $b$ changes.

```js
// at the mass of the Z, from 1/α = 127.906, sin²θ = 0.2312 and α_s = 0.1187
const today = { at: 91.1876, alpha: { colour: 0.1187, weak: 1 / (127.906 * 0.2312), Y: 1 / (127.906 * 0.7688) } };
const r = run(sm, today);
r.inverse(1e15);                                             // {"colour":41.88,"weak":44.70,"Y":65.68}
const scales = { Y: "3/5" };
crossing(r, "Y", "weak", { scales }).log10;                  // 13.01
crossing(r, "Y", "colour", { scales }).log10;                // 14.4
crossing(r, "weak", "colour").log10;                         // 17.01
r.poles.at(-1).log10;                                        // 41.23
```

The three forces of the Standard Model come close to each other and miss. With the partners of supersymmetry at 1000 GeV they meet near $2\cdot10^{16}$ GeV. And hypercharge would become infinite at $10^{41}$ GeV, far beyond the scale where gravity matters.

- **The scale of a charge.** U(1) charges could all be twice as large with half the coupling. Inside a bigger simple group they are fixed, and `alike` finds the factor for their squares: $3/5$ for hypercharge. That takes a group in which each factor sits with index 1, as SU(3) and SU(2) do in SU(5). `alike` gives `null` if the fermions can't be whole multiplets of such a group. A factor may also sit in a bigger group with another index, for example as $\mathrm{diag}(U, U)$, and `null` doesn't rule that out. Nor does a number mean that there is such a group.
- **Poles.** `poles` lists where a coupling becomes infinite. `above: false` marks a force that gets strong on the way down, as colour does. One loop gives that scale only as an order of magnitude.
- **Two U(1)s** leak into each other, because a field with both charges joins them. `abelian` is therefore a table, and `inverse` has an entry such as `"Y,X"`. The matrix $1/\alpha$ still runs in straight lines, and they have one pole together, `"Y,X"`: where the matrix is no longer positive. That comes before either would have its own.

## What it was checked against

Each number below was worked out in at least two ways that share no code.

- **Representations:** $\dim$, $T$, $A$ and whether they are real, pseudoreal or complex, for 81 representations of 17 groups. [SymPy](../tests/symbolic/gauge.py) sums over their weights, from Freudenthal's recursion. [The Wolfram Language](../tests/symbolic/gauge.wls) does it for those of SU($n$), from the patterns of Gelfand and Tsetlin. Published tables (Aranda, Diaz-Cruz and Rojas, [arXiv:0907.4552](https://arxiv.org/abs/0907.4552)) agree for SU(5), and for eight kinds of representation for every $n$.
- **Anomalies:** 21 theories, 5 of them broken on purpose, by the cube of a general generator over all states, with no list of conditions. For one generation of the Standard Model all 1728 triangles are worked out from matrices, and for SU(5) all 13824.
- **$b$:** as published for the Standard Model, supersymmetry and Pati–Salam ([arXiv:1907.10238](https://arxiv.org/abs/1907.10238)), two left-right symmetric theories ([arXiv:1311.3228](https://arxiv.org/abs/1311.3228), [arXiv:2112.14483](https://arxiv.org/abs/2112.14483)) and SU(5) with a 15 ([hep-ph/0607208](https://arxiv.org/abs/hep-ph/0607208)).
- **Whether the forces meet:** the ratio that decides it is $0.719 \pm 0.005$ as measured and 0.53 in the Standard Model, as in [hep-ph/0504276](https://arxiv.org/abs/hep-ph/0504276).
- **Lean** proves the list of conditions, the straight lines, and $T$ and $A$ for every representation of SU(2) and SU(3) and the usual ones of SU($n$): [what is proved](proofs.md#gauge-theories).

`node tests/js/gauge.test.mjs` and `python3 tests/symbolic/gauge.py` repeat it.

## Where it stops

- **One loop.** Two loops shift where couplings meet, and by how much is not worked out here. Masses switch fields on at once, with no matching beyond that.
- **No breaking.** The whole group is taken to hold at every scale. For a group that breaks on the way, run the theories above and below it one after the other. Nothing here says whether a scalar field does break it.
- **No other interactions.** Which couplings between fermions and scalars are allowed, and what they do, is not worked out, and neither are masses.
- **Spacetime** is taken to have an ordinary spin structure. For the Standard Model with any number of further U(1)s, Pati–Salam and SU(3)³ it is known that no other anomaly exists then ([arXiv:1910.11277](https://arxiv.org/abs/1910.11277)). For other products of groups the module does not claim that. A group divided by its centre, as SU(3) × SU(2) × U(1)/Z₆, restricts the charges further, and that is not checked.
- **No strong forces.** Where a coupling is not small, none of this holds, and what the theory then does, such as which hadrons it has, is out of reach.
