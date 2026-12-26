# Symmetry, taken apart

This page derives what the [Symmetry lab](https://tonyxtyan.github.io/QMKit/demo/symmetry/) shows: what has to be added to an equation so that things can be turned at each place by itself. That a turn of
everything alike keeps something is in [Noether's theorem, taken apart](noether.md).

## A point of view that moves

The first step has a ball that floats freely, seen from a lift at the height $h(t)$. Outside its Lagrangian is $\tfrac12 m\dot y^2$. With $y \to y + h(t)$ this becomes

```math
\tfrac12 m(\dot y + \dot h)^2 = \tfrac12 m\dot y^2 - m\,y\,\ddot h + \frac{\mathrm d}{\mathrm dt}\Big(m\,y\,\dot h + \tfrac12 m\!\int\!\dot h^2\,\mathrm dt\Big) .
```

A total time derivative changes no motion. What is left, $`-m\,y\,\ddot h`$, is the weight of a ball in a field $g = \ddot h$. So the Lagrangian $\tfrac12 m\dot y^2 - m g y$ keeps its form for every $h(t)$ if the field goes along,
$g \to g - \ddot h$. That is the principle of equivalence for a field that is the same everywhere in the lift. A shift that also differs from place to place leads to general relativity, which is not
in the lab.

## The phase, place by place

With $\psi\to e^{i\alpha(x, y)}\psi$ the derivative also acts on $\alpha$. To first order the Lagrangian changes by $-\nabla\alpha\cdot j$, where $j = \operatorname{Im}(\psi^*\nabla\psi)/m$ is the current. (The
sheet turns the phases back, by $-\alpha$, so the sign there is the other.) It stays as it is if $\nabla\psi$ becomes $(\nabla - iqA)\psi$, with a field that goes along: $A \to A + \nabla\alpha/q$. That is the
vector potential.

A field that is nothing but a slope, $A = \nabla\alpha/q$, can be turned away again. One with a swirl, $B = \partial_x A_y - \partial_y A_x \neq 0$, can not: it is a magnetic field, and the slider adds an even one. Its own
motion, and with it light, comes from a further term $-\tfrac14F_{\mu\nu}F^{\mu\nu}$, which the lab leaves out.

The electron lives on 60 by 60 points with the field on the links between them: a hop along a link from $a$ to $b$ carries the phase $`q\int_a^b A\cdot\mathrm dl`$. Turning the phases at the points and adding their
differences to the links then changes nothing at all, whatever the spacing, as in lattice gauge theory. Each step of time does the hops pair by pair, each one exactly.

Beside the electron the lab runs a copy that has been turned, and says how far the two have come apart. The copy with its field is worked out by itself and not from the electron.

## Turns that mix kinds

Let $\psi$ be a list of two or three numbers at each place: electron and neutrino, or the three colours of a quark. A turn is a matrix $U = e^{i\theta}$ with $\theta = \theta_a T_a$, from SU(2) with three
directions or from SU(3) with eight. The rest is as for the phase. The derivative becomes $`\nabla - igA`$ with a matrix $A$, and with $\psi \to U\psi$ the field has to go along as

```math
A \to U A\,U^\dagger - \frac{i}{g}\,(\nabla U)\,U^\dagger .
```

On the lattice the field is a matrix $W_{ab}$ on each link, which brings $\psi$ from $b$ to $a$, and $W_{ab} \to U_a W_{ab} U_b^\dagger$. The hops and the steps of time are again exact, and so is the symmetry.

The field that the lab lets in is the one that the turns call for, $W_{ab} = U_aU_b^\dagger$. Round any small square its matrices multiply to one, so its strength $F$ is nought everywhere, and a turn can take all of it away. The step
checks that the equation holds in every frame. It has no term $-\tfrac14F^2$, so there are no ripples of W or gluons, they do not pull on each other, and nothing here confines a quark. Only the
step of light has a field with a strength of its own, the swirl.

**Masses.** A term $`-\tfrac12\delta\,\psi^\dagger\sigma_3\psi`$ makes the first kind heavier. It changes by $`-\tfrac12\delta\,i\psi^\dagger[\sigma_3, \theta]\psi`$, whether there is a field or not. With $\Phi$ in the place of
$\delta\sigma_3$, and $\Phi \to U\Phi U^\dagger$, nothing changes. The lab uses this stand-in because its waves have no spin. In the Standard Model the term is $`-y\,\bar\psi_L\varphi\,\psi_R`$, with a pair $\varphi$ of complex
numbers.

## The Higgs field

The energy $`\lambda(|\varphi|^2 - \tfrac12 v^2)^2`$ does not change when $\varphi$ is turned, and is lowest where $|\varphi| = v/\sqrt2$, which is no single point. The term $|D\varphi|^2$ then gives W the mass $\tfrac12 gv$, and the
other term gives a fermion the mass $yv/\sqrt2$. All go as $v$, which is 246 GeV in the cold. In the lab $v$ falls with the temperature as $`v\sqrt{1 - T^2/T_0^2}`$ with $T_0 = 160$ GeV. That is the simplest
estimate of its kind. In the Standard Model the change is smooth, near the same temperature.

Tipping the hat adds a term $`-\varepsilon\,\mathrm{Re}\,\varphi`$, which breaks the symmetry openly. The size is then that of the one lowest point, in the units of the map $`10\,r\,(r^2 - 1 + T^2/T_0^2) = 3\,\varepsilon`$, and the masses in the race go by it.
They are what the size gives and nothing more: what a hot gas adds to a particle's mass is left out.

The map solves $\ddot\varphi = c^2\nabla^2\varphi - \partial V/\partial\varphi^* - \gamma\dot\varphi$ with some noise, for one complex number at each of 48 by 48 places and in units of its own. The regions and whirls are those of a global symmetry. For a
local one the direction in the hat is not an observable.

## The eightfold way

Turning up, down and strange quarks into each other, everywhere alike, changes only the masses. If $m_s$ was equal to $m_u$ and $m_d$, all of a family would weigh the same. The families are the
representations of SU(3): three quarks make $`3\otimes3\otimes3 = 10\oplus8\oplus8\oplus1`$, and a quark with an antiquark $`3\otimes\bar3 = 8\oplus1`$. With charm, SU(4) gives 20 particles of spin 3/2, 20 of spin ½, and 16 mesons of each kind.

A particle stands at the sum of the places of its quarks, and these are the corners of a tetrahedron. If each strange quark adds as much, the ten have equal steps, and the last one follows from the
others: 1232, 1385, 1533 and then about 1684 MeV. Measured are 1672. For the eight, Gell-Mann and Okubo found

```math
\frac{N + \Xi}{2} = \frac{3\Lambda + \Sigma}{4} , \qquad 1129 \text{ and } 1135\ \text{MeV}.
```

This symmetry is global and only roughly there. It makes families and no force, and has nothing to do with the SU(3) of colour.

## All on one map

The three turns are colour, the weak turns of the left-handed pairs, and a phase at the rate of the hypercharge $Y$, with $Q = T_3 + Y/2$.

| | colours | weak | $Y$ |
|---|---|---|---|
| up and down, left-handed | 3 | 2 | 1/3 |
| up, right-handed | 3 | 1 | 4/3 |
| down, right-handed | 3 | 1 | −2/3 |
| neutrino and electron, left-handed | 1 | 2 | −1 |
| electron, right-handed | 1 | 1 | −2 |
| Higgs field | 1 | 2 | 1 |

A mass term $\bar\psi_L\psi_R$ turns with the phase $Y_R - Y_L$, which is not nought for any of them, and the weak turns act on its left half only. With the Higgs field between the two, $Y_R - Y_L \pm 1 = 0$ for all.

The two sums on the right are $\sum Y$ over the left-handed pairs, and $\sum Y^3$ over the left-handed particles minus the right-handed ones. The quantum theory holds together only if both are nought: $3\cdot\tfrac13 - 1 = 0$, and $-6 + 6 = 0$. Two more conditions are met by quarks and by leptons alone.

## What checks it

[`tests/symbolic/noether.py`](../tests/symbolic/noether.py) checks the lift, the covariant derivative for one, two and three kinds, and the sums with SymPy. [`tests/js/demos/symmetry.test.mjs`](../tests/js/demos/symmetry.test.mjs) checks that a copy with its field goes on alike. None of it is in Lean yet.
