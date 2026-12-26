# Noether's theorem, taken apart

This page derives what the [Noether lab](https://tonyxtyan.github.io/QMKit/demo/noether/) shows. Its first step is a ball of mass $m$ that slides without friction on a floor
whose height is an energy $V$.

## The theorem as it is used here

The Lagrangian is kinetic minus potential energy, $ℒ = T - V$. Each floor has one coordinate $u$ along which it can be moved: the angle $\varphi$ of the bowl, and $x$ in the valley.
A symmetry moves that coordinate by $`\varepsilon\,\xi`$ and the time by $`\varepsilon\,\tau`$, with $\xi$ and $\tau$ constant. Along any motion that obeys the Euler–Lagrange equations

```math
Q = \xi\,\frac{\partialℒ}{\partial\dot u} - \tau\,E , \qquad
\frac{\mathrm dQ}{\mathrm dt} = \xi\,\frac{\partialℒ}{\partial u} + \tau\,\frac{\partialℒ}{\partial t} , \qquad
E = \sum_i \dot q_i\,\frac{\partialℒ}{\partial\dot q_i} - ℒ .
```

The first term is the Euler–Lagrange equation itself, and the second follows from it by differentiating $E$. If the Lagrangian does not change, the right side is zero and $Q$ is kept. This is a
special case of what Emmy Noether proved in 1918 for any continuous symmetry of an action (Nachr. Ges. Wiss. Göttingen, 235–257).

| | $\xi$ | $\tau$ | kept |
|---|---|---|---|
| turn, or shift | 1 | 0 | $L_z = m r^2\dot\varphi$, or $p_x = m\dot x$ |
| wait | 0 | −1 | $E$ |
| both at once | $-\Omega$, or $-u$ | −1 | $E - \Omega L_z$, or $`E - u\,p_x`$ |

## The two floors

```math
\begin{aligned}
ℒ_\text{bowl} &= \tfrac12 m(\dot r^2 + r^2\dot\varphi^2) - \tfrac12 k r^2 - \tfrac12 s r^2\cos 2(\varphi-\Omega t) - \tfrac12 k a r^2\cos\omega t - F r\cos\varphi
\\ ℒ_\text{valley} &= \tfrac12 m(\dot x^2 + \dot y^2) - \tfrac12 k y^2 - A\cos q(x-ut) - \tfrac12 k a y^2\cos\omega t - F x
\end{aligned}
```

The squash $s$ and the bumps $A$ hold $u$ and $t$ only as $\varphi-\Omega t$ and $x-ut$. So turning by $`\Omega\,\mathrm dt`$ and waiting for $\mathrm dt$ undo each other, and the
combination is kept while neither part is. For the bowl it is the Jacobi integral of celestial mechanics. Written with the velocity against the moving pattern,

```math
E - \Omega L_z = \tfrac12 m\,|\mathbf v - \boldsymbol\Omega\times\mathbf r|^2 + V - \tfrac12 m\,\Omega^2 r^2 ,
```

so the ball cannot go where $V - \tfrac12 m\Omega^2r^2$ is greater than what is kept. That is the blue line.

An even tilt is a special case. A shift changes $ℒ$ by a constant, which is the time derivative of $-\varepsilon F t$, so the action is the same but for its ends, and $p_x + Ft$ is kept. The lab
shows the plainer half: $p_x$ alone changes, at the steady rate $-F$.

## How the lab works it out

`demos/parts/noether.js` holds each term as an exact polynomial in its symbols, with a sine or cosine, and differentiates it by rule. Pieces that are alike are always added, so a law holds if and
only if nothing is left. The height of the floor and the pushes on the ball come from the same terms. The motion goes in steps of 1/120 s by Yoshida's fourth-order method.

While a setting changes, over 0.8 s, the shape of the floor depends on time in one more way, and the energy changes for that too. The lab marks this stretch in its chart.

## What the first step leaves out

- **Friction** has no term in a Lagrangian of this kind.
- **Rolling**, and the ball's motion up and down the slope: height counts only as energy.
- **Quantum mechanics.** The last section has an electron on a table. For a wave on these two floors the averages obey the same laws, such as $`\frac{\mathrm d}{\mathrm dt}\langle L_z\rangle = \langle\partialℒ/\partial\varphi\rangle`$.

## Two bodies

Two bodies pull on each other through a spring. With $d = |\mathbf r_1 - \mathbf r_2|$ and $M = m_1 + m_2$:

```math
ℒ = \tfrac12 m_1\dot{\mathbf r}_1^2 + \tfrac12 m_2\dot{\mathbf r}_2^2 - \tfrac12 k(t)(d - d_0)^2 - \tfrac12\kappa r_1^2 - g(m_1 y_1 + m_2 y_2) .
```

The last two terms are a hook that ties the first body to the middle of the table, and a tilt of the table. Both are absent to begin with.

| Done to both | Kept | What breaks it |
|---|---|---|
| shift | $`\mathbf P = m_1\dot{\mathbf r}_1 + m_2\dot{\mathbf r}_2`$ | $\dot{\mathbf P} = -\kappa\mathbf r_1 - gM\hat{\mathbf y}$ |
| turn | $L_z$ of both | $\dot L_z = -gMX$ |
| push | $\mathbf P t - M\mathbf R$ | $t$ times the first row |
| wait | $E$ | $`\tfrac12\dot k(d-d_0)^2`$ |

Here $\mathbf R = (X, Y)$ is the middle of the two. The spring's energy depends only on $\mathbf r_1 - \mathbf r_2$. So a shift gives $\mathbf F$ for one body and $-\mathbf F$ for the other: Newton's third
law. A push, $\mathbf r_i \to \mathbf r_i + \mathbf u t$, changes the first two terms by $\mathbf u\cdot\mathrm d(M\mathbf R)/\mathrm dt$. That is a total time derivative and moves into the quantity.

## A planet

With $m = 1$, and $\varphi$ the angle of the planet:

```math
ℒ = \tfrac12\dot{\mathbf r}^2 + \frac{k(t)}{r} + \frac{\beta}{r^2} + \frac{s\cos 2\varphi}{r^3} .
```

A turn keeps $L_z$ and waiting keeps $E$, with $\dot L_z = -2s\sin 2\varphi/r^3$ and $\dot E = -\dot k/r$. Without $\beta$ and $s$ and with a steady $k$ there is a third kept quantity, the Laplace–Runge–Lenz vector,
here divided by $k$:

```math
\mathbf e = \frac{\dot{\mathbf r}\times\mathbf L}{k} - \frac{\mathbf r}{r} .
```

It points from the star to the nearest point of the orbit, and its length is the eccentricity. The symmetry behind it changes $`x_i`$ by $`\dot x_i x_n - \tfrac12 x_i\dot x_n - \tfrac12\delta_{in}\,\mathbf r\cdot\dot{\mathbf r}`$ and so
mixes places with speeds. The extra pull turns the vector sideways,

```math
\dot{\mathbf e} = \frac{2\beta L}{k r^3}\,\hat{\boldsymbol\varphi} .
```

For a small $\beta$ that makes about $2\pi\beta/L^2$ in one round, counted against the way the planet goes when $\beta$ is negative and along with it when it is positive. While $\mathbf e$ is kept, the tip of the speed runs on a circle.

## The phase of an electron

The lab's last step has the Lagrangian of the Schrödinger equation on a flat table, with $\hbar = 1$:

```math
ℒ = i\psi^*\dot\psi - \frac{|\nabla\psi|^2}{2m} - V(x, y)\,|\psi|^2 .
```

Turn every phase by the same angle. Each term holds as many $\psi$ as $\psi^*$, so none changes, and $`N = \int|\psi|^2\,\mathrm d^2x`$ is kept: the amount of electron, and with it the charge $-eN$.
A term $-\tfrac12\Delta(\psi^2 + \psi^{*2})$ does change. It gives

```math
\frac{\mathrm dN}{\mathrm dt} = -2\Delta\int\operatorname{Im}\psi^2\,\mathrm d^2x ,
```

so electrons come and go in pairs. It stands for a store of pairs outside the picture, such as a condensate. No experiment has seen charge appear out of nothing. In the lab the wave is an ordinary
field, so this shows the bookkeeping and no real material.

## What checks it

[`tests/symbolic/noether.py`](../tests/symbolic/noether.py) derives every row of these tables again with SymPy, and [`tests/js/demos/noether.test.mjs`](../tests/js/demos/noether.test.mjs) compares them with the motion. None of it is in Lean yet.

What happens if each place is turned by an angle of its own is in [Symmetry, taken apart](symmetry.md).
