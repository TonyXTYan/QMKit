# Hofstadter butterfly

In [the lab](https://tonyxtyan.github.io/QMKit/demo/hofstadter/) a particle hops on a square lattice in a magnetic field. The energies that it can have, drawn against the field, are the Hofstadter butterfly. Between them are gaps, and each gap says which way a wave runs along the edge of the lattice. This page derives what the lab computes. $\hbar = J = a = 1$, so energies are in $J$, times in $\hbar/J$ and lengths in sites.

The numbers come from [`demos/parts/harper.js`](../demos/parts/harper.js), and the wave from [`demos/hofstadter.js`](../demos/hofstadter.js). Neither uses the library.

## The field

A particle on a site hops to each of its four neighbours with the amplitude $-1$. A magnetic field gives a hop from $\mathbf r$ to $\mathbf r'$ the phase $\frac{q}{\hbar}\int\mathbf A\cdot d\mathbf r$. With $\mathbf A = (By, 0, 0)$ only hops along $x$ get one:

```math
(H\psi)_{x,y} = -e^{2\pi i\alpha y}\,\psi_{x-1,y} - e^{-2\pi i\alpha y}\,\psi_{x+1,y} - \psi_{x,y-1} - \psi_{x,y+1},\qquad \alpha = \frac{qBa^2}{h}.
```

Once round a square, against the clock, that makes $2\pi\alpha y - 2\pi\alpha(y+1) = -2\pi\alpha$. So $\alpha$ is the flux through a square in units of $h/q$, and for a positive charge a positive $\alpha$ is a field into the page. Only the phase round a closed way can be observed, and a whole turn changes nothing, so $\alpha$ and $\alpha + 1$ are the same.

## The butterfly

At a flux of $p/q$ the phases repeat after $q$ rows. A wave $e^{ik_xx}$ along $x$ then leaves Harper's equation for the $q$ rows of a cell, whose matrix has $-2\cos(k_x - 2\pi py/q)$ on its diagonal and $-1$ beside it, with $e^{\pm iqk_y}$ on the hop round the cell. Its $q$ eigenvalues are the $q$ bands.

No search through all momenta is needed for their edges. The momenta enter the characteristic polynomial only as the constant $-2\cos qk_x - 2\cos qk_y$, up to its sign (Chambers, 1965). So every band runs from its energy at $k_x = k_y = 0$ to that at $k_x = k_y = \pi/q$. Two matrices for each fraction give the butterfly, and at these two momenta they are real.

- **No flux:** one band, from $-4$ to $4$.
- **Half a quantum:** $E = \pm2\sqrt{\cos^2k_x + \cos^2k_y}$, two bands that touch at 0.
- **Mirror images:** turn the sign of $\psi$ on every other site, and $H$ becomes $-H$. So the butterfly is the same upside down. Turning the field over takes $H$ to its complex conjugate, so it is also the same from left to right.

The picture has every fraction with a denominator of up to 40.

## The number in a gap

Count the states below a gap, for each site: $n$. At $p/q$ that is $r/q$ above band $r$. As long as the gap stays open while the field changes, two whole numbers belong to it:

```math
n = s + t\,\alpha .
```

The slope $t = \partial n/\partial\alpha$ is the Chern number (Thouless and others, 1982; Středa, 1982). On this lattice it is the one solution of $r = qs + pt$ with $|t| < q/2$. A gap ends where another fraction with $q \le 2|t|$ comes: there the energies on both sides of it meet. This is how the lab finds the outline of each coloured gap, up to $|t| = 16$.

The two large gaps have $t = \pm1$. Below the lower one lie $\alpha$ states for each site, for every flux between 0 and 1/2, so it is above band $p$ at $p/q$, and its Chern number is $+1$. The upper one is its mirror image, with $-1$. For a field the other way both change sign.

## The edge

Take a strip that is endless along $x$ and 24 rows high. Its energies against $k_x$ are the chart beside the lab. The bands of the endless lattice are there, and lines that cross the gaps between them. A state on such a line sits at one edge, and moves along it at

```math
v = \frac{\partial E}{\partial k_x} = \sum_y 2\sin(k_x - 2\pi\alpha y)\,|\psi_y|^2 .
```

In a gap with the Chern number $t$ each edge has $|t|$ more lines that go one way than the other (Hatsugai, 1993). In the two large gaps one line for each edge goes all the way across, and others at most dip in from a band and turn back. At the top edge it goes to the right for $t = +1$ and to the left for $t = -1$, and at the bottom the other way. A wave with energies in the gap has nowhere to turn back to, whatever the edge looks like, until it is so close to the other edge that it can cross.

The lab builds the wave from the states on that line alone: a sum over $k_x$ with a Gaussian weight of width $1/w$ about the middle of the gap, where $w$ is the width of the wave. States outside the gap are left out. For fluxes from 0.04 to 0.48 that leaves a wave of a few sites. Beyond them the gap is narrower than what so short a wave needs, though it is still open, and the lab starts a plain wave along the top row instead and says so. For the upper gap every other site gets the opposite sign.

## The bulk

The other start is a round Gaussian away from the edges, $`e^{-(u^2+v^2)/2w^2}\,e^{i\phi}`$ with $u$ and $v$ counted from its middle at height $y_0$. Its momentum depends on the gauge, but what moves it is $\nabla\phi - q\mathbf A$. With

```math
\phi = u + 2\pi\alpha\left(y_0u + \tfrac12uv\right)
```

that is $(1, 0)$ in the middle, and the same at every height and every flux. Near its lowest energy a particle on the lattice moves like a free one of mass $1/2$, so a weak field turns it round a circle of radius $1/(2\pi|\alpha|)$ in the time $1/(2|\alpha|)$. At a flux of 0.04 these are 4 sites and 12.5. The lab's wave takes about 15, because with a momentum of 1 it is already a little slower than a free particle. In a strong field the circle is smaller than a square: the middle stays where it is, and the wave spreads to all sides.

## The steps in time

$`e^{-iH\,dt}`$ is a sum of Chebyshev polynomials of $H/4.05$ up to the 12th, with Bessel functions as their weights. With $dt = 0.15$ what is left out is below $10^{-16}$. Sites that are cut out have no hops. A cut takes the part of the wave that was there and scales the rest back to 1, as a measurement that did not find the particle there would. It is not made if less than a thousandth of the wave would be left.

The flux goes in hundredths, but 0.33 and 0.17 count as 1/3 and 1/6.

## What it was checked against

- **The bands:** their edges agree to $2\cdot10^{-14}$ with a search over the whole Brillouin zone, for seven fractions up to 33/100. The lowest energies at a small flux are Landau levels, $-4 + 4\pi\alpha(n + \tfrac12)$ and a term in $\alpha^2$.
- **The Chern numbers:** all gaps at nine fractions from 1/6 to 3/7 have those that the Berry curvature gives, summed over the zone.
- **The wave:** after 24 $\hbar/J$ it agrees to $10^{-14}$ with one worked out from all 768 states of the lattice, at 265 settings. The norm drifts by $10^{-14}$. The currents add up to how fast the middle of the wave moves.
- **The edge:** with the notch in its way, and for fluxes from 0.06 to 0.47 of either sign, at least 91% of the wave is within three sites of an edge after 24 $\hbar/J$, and at least 81% is past the notch. With no field 43% is near an edge.

[The tests](../tests/js/demos/hofstadter.test.mjs) repeat the main ones. The formulas on this page are [derived with SymPy](../tests/symbolic/hofstadter.py) and [once more in the Wolfram Language](../tests/symbolic/hofstadter.wls), and [some are proved in Lean](proofs.md#hofstadter-butterfly).

## Where it stops

One particle without spin, no disorder, no hops past the nearest neighbour, no other particles. Between neighbouring fractions the outlines of the gaps are straight lines, and gaps with $|t| > 16$ are not drawn, so the finest parts of the butterfly look fuller than they are.

## Read more

- P. G. Harper, *Proceedings of the Physical Society A* **68**, 874 (1955)
- W. G. Chambers, *Physical Review* **140**, A135 (1965)
- D. R. Hofstadter, *Physical Review B* **14**, 2239 (1976)
- D. J. Thouless, M. Kohmoto, M. P. Nightingale and M. den Nijs, *Physical Review Letters* **49**, 405 (1982)
- P. Středa, *Journal of Physics C* **15**, L717 (1982)
- Y. Hatsugai, *Physical Review Letters* **71**, 3697 (1993)
- D. Osadchy and J. E. Avron, *Journal of Mathematical Physics* **42**, 5665 (2001), for the butterfly in colour
