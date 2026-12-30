# Sound in a flat condensate

In [the lab](https://tonyxtyan.github.io/QMKit/demo/slab-sound/) the two waves travel freely. The bars ask a second question. If we damp a mode of the lower slab by watching it and pushing back, how much energy does the measurement noise leave in it?

Try **Double the thickness**. The wave in the lower slab falls behind. Choose **Match the waves** to double the interaction as well and the crests stay together. Now choose **Change the profile**. The same atoms crowd towards the middle of the slab and the lower wave pulls ahead.

## One wave in a slab

Measure length in units of the reference thickness and take $\hbar=m=1$. Write the condensate as $\psi(x,y,z)=\phi(x,y)\chi(z)$, with the axial wave normalised to one. Then $|\phi|^2$ counts atoms per unit area. Projecting the three-dimensional contact term $g|\psi|^2\psi$ onto $\chi$ gives the planar equation, after removing the constant axial energy,

```math
i\partial_t\phi=-\tfrac12\nabla_\perp^2\phi+g_2|\phi|^2\phi,
\qquad g_2=g\int_0^H|\chi(z)|^4\,dz.
```

For the uniform mode of a periodic slab, $\chi=1/\sqrt H$ and $g_2=g/H$. The uniform axial subspace is invariant. Multiplying both $H$ and $g$ by the same factor preserves the entire planar equation. This compares separate slabs prepared with the same planar initial state. Moving walls during a run could excite other modes.

For rigid walls try $\chi=\sqrt{2/H}\sin(\pi z/H)$. The mean of the fourth power of a sine is $3/8$, so $g_2=3g/(2H)$. The sine is a fixed trial profile. Interactions can deform it, especially when the planar interaction energy is comparable to the axial excitation gap $3\pi^2/(2H^2)$. Even this frozen approximation gives a different coupling from that of the periodic slab.

For background areal density $n$, the interaction energy is $\mu=g_2 n$. Linearise around $\sqrt n$ in a frame rotating at $\mu$. The real and imaginary Fourier amplitudes $a,b$ satisfy

```math
\dot a=\epsilon b,\qquad \dot b=-(\epsilon+2\mu)a,\qquad
\epsilon=k^2/2,\qquad \omega^2=\epsilon(\epsilon+2\mu).
```

Thus a density crest travels at $\omega/k$ and the long-wave sound speed is $\sqrt{\mu}$. The picture spans three wavelengths at the chosen $k$. The vertical scale exaggerates a small density perturbation.

## How much energy does a density reading miss?

Take one real normal coordinate $x$ of the density wave and scale it to give unit oscillator mass. Write $v$ for its velocity. Filter a measurement of $x$ at bandwidth $B$ and push against the rate of change of the filter output $z$. For positive gain $\gamma$, angular frequency $\omega$ and bandwidth $B$, the classical equations are

```math
dx=v\,dt,\qquad dz=B(x-z)\,dt+B\sqrt S\,dW,\qquad
dv=-\omega^2x\,dt-\gamma\,dz.
```

Here $W$ is a standard Wiener process, so the measurement noise has two-sided intensity $S$. The same noise drives $v$ and $z$ with opposite signs. The characteristic polynomial of the drift is
$s^3+Bs^2+(\omega^2+\gamma B)s+B\omega^2$. Its roots have negative real parts by the cubic stability criterion, since all coefficients are positive and $B(\omega^2+\gamma B)>B\omega^2$.

Set the time derivatives of the six second moments to zero. From the equations for $x^2,v^2,xz,z^2$ we find

```math
\langle xv\rangle=0,\quad
\langle vz\rangle=-\gamma BS/2,\quad
\langle x^2\rangle-\langle xz\rangle=\gamma S/2,\quad
\langle z^2\rangle-\langle xz\rangle=BS/2.
```

In the equation for $vz$ the Itô cross term is $-\gamma B^2S dt$. It cancels the two filter terms, leaving $\langle xz\rangle=0$. The equation for $xv$ then gives

```math
\langle x^2\rangle=\gamma S/2,\qquad
\langle v^2\rangle=(\omega^2+\gamma B)\langle x^2\rangle.
```

The potential energy $U=\omega^2\langle x^2\rangle/2$ stays fixed as the bandwidth rises. The kinetic energy $K=\langle v^2\rangle/2$ grows. Doubling the potential energy as if the two shares were equal underestimates the total by a factor

```math
\frac{U+K}{2U}=1+\frac{\gamma B}{2\omega^2}.
```

With the initial settings $\omega^2=0.75$, $\gamma=0.5$ and $B=3$, this factor is two. Try **Fast filter** and watch it rise. The bars share a scale set by the total at each setting.

These are steady ensemble means for noise from a single measurement channel. The model omits quantum back-action, other driving forces and delays. It gives no absolute temperature limit. For an atom under continuous quantum measurement see [Measurement and feedback](feedback.md).

The [lab source](../demos/slab-sound.js) exports `slabMode` and `feedbackMoments`. The [checks](../tests/js/demos/slab-sound.test.mjs) integrate the axial profile and verify the full stationary covariance equation.
