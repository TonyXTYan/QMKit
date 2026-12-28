# Quantum measurement theory

In the [lab](https://tonyxtyan.github.io/QMKit/demo/quantum-measurement/), try **Resolve two wells**. The atoms are all on the left and all on the right in superposition.
A pulse acquires opposite phases in the two branches. Look at **Before** and **Coupled**. Where did the fringes on the sphere go?
Press **Measure y** and compare the same pulse again. Each further press sends fresh light through the atoms left by the previous reading.

Try **One photon** next. The sphere turns, yet the distribution of readings tells you nothing about which well is occupied.
A number state only acquires a phase, which cancels from its quadrature density.
**Rewind** restores the original state and random draws. Repeat the presses to replay them. For a reproducible automatic sequence choose **Pulse train** and set the seed under advanced settings.
Changing a preparation or coupling starts a new run. Changing the view or the optical window keeps the record.

The two-mode setting takes inspiration from [Zhu, Mehdi, Hope and Haine (2025)](https://doi.org/10.1103/PhysRevA.111.013104)
([preprint](https://arxiv.org/abs/2408.17092)). Here we isolate the measurement. There is no tunnelling, interaction between atoms, thermal bath or feedback.
For control see [Measurement and feedback](feedback.md).

## What the pulse measures

Use $\hbar=1$ and a chosen unit of time. With $N$ atoms, index $i$ denotes $|N-i,i\rangle$ in left and right order.
The Schwinger spin has $j=N/2$, $J_+=a_L^\dagger a_R$, $J_-=J_+^\dagger$ and $J_z=(n_L-n_R)/2$ with eigenvalues $m=j-i$.
A spin coherent state puts each atom in the same superposition with amplitudes $\cos(\theta/2),\sin(\theta/2)$.
The cat adds the states at $\theta$ and $\pi-\theta$ with equal sign and normalises. At the equator they coincide. The NOON state adds the two poles.

For light, $x=(b+b^\dagger)/\sqrt{2}$ and $y=(b-b^\dagger)/(i\sqrt{2})$. Each has vacuum variance $1/2$.
The even cat adds coherent states of real amplitudes $\pm\alpha$. Positive squeezing $r$ reduces the vacuum spread in $x$ by $e^{-r}$.
With optical coefficients $c_k$, the negative interaction energy gives a **positive** phase,

```math
H=-\lambda J_z b^\dagger b,\qquad U=e^{+i\phi J_z b^\dagger b},\qquad
\phi=\lambda t,\qquad |u_m\rangle=\sum_k c_k e^{i\phi mk}|k\rangle.
```

The joint density has optical blocks $\rho_{mn}|u_m\rangle\langle u_n|$. Tracing the light multiplies each atomic entry by
$\langle u_n|u_m\rangle$. Tracing the atoms gives $\sum_m\rho_{mm}|u_m\rangle\langle u_m|$.
Populations are unchanged if the result is ignored. For coherent light the overlap is $\exp[\alpha^2(e^{i\phi(m-n)}-1)]$ before truncation.

Writing $h_k$ for normalised real oscillator wavefunctions, the quadrature amplitude and Born density are

```math
K_m(y)=\sum_k c_k e^{i\phi mk}(-i)^k h_k(y),\qquad
p(y)=\sum_m \rho_{mm}|K_m(y)|^2,\qquad
\rho'_{mn}=\rho_{mn}K_m(y)K_n(y)^*/p(y).
```

Integration of $p(y)\rho'$ gives the atomic partial trace by orthogonality. The lower plot always describes the coupled pulse, with the last reading marked.
An ideal quadrature eigenstate has no finite norm. The detector consumes the pulse, so **Measured** replaces its map with the record.

## Pictures and numerical limits

The sphere uses the library's spin kernel at ordering zero, with $W(\Omega)=\sum_m\Delta_m p_m(\Omega)$ for the probabilities along the displayed direction.
Its spherical average is $1/(N+1)$. The optical map shows $\pi W(x,y)$, with vacuum $W=e^{-(x^2+y^2)}/\pi$ and $`\int W\,dx=p(y)`$ for the coupled light.
Brightness shows magnitude on a compressed scale. Negative Wigner values describe interference and cannot be sampled as probabilities.

The pulse evolution is exact in the retained basis. The lab keeps levels zero through one less than **Optical levels**, then normalises.
The omitted weight is one minus the retained norm squared. The interaction preserves photon number. Above $10^{-5}$ the lab warns to increase the cutoff.
For large squeezing even 48 levels can be insufficient. Check stability by raising the cutoff or reducing squeezing.
Sampling uses point values with spacing 0.05 on $[-12,12]$ and renormalises their weights. This approximates ideal detection, with no averaging over a detector pixel.
The optical map crops the plane and interpolates radial functions. The numerical tests compare its marginal to a shifted vacuum density.

## From pulses to current

For coherent light at fixed $m$, the mean of $y$ is $\sqrt{2}\alpha\sin(m\phi)$.
Take $`\alpha\phi=\sqrt{\kappa\,dt}`$ and $`dY=\sqrt{2\,dt}\,y`$. Undo the mean atomic rotation $e^{i\alpha^2\phi J_z}$ each step.
Expanding the overlap above then gives dephasing $1-\kappa(m-n)^2dt/2$ to first order.
Linearising the mean gives signal $`2\sqrt{\kappa}m\,dt`$ in noise of variance $dt$.
Keeping a fraction $\eta$ of the signal power and replacing the lost part with vacuum gives the Itô equations, with $J=J_z$,

```math
dY=2\sqrt{\eta\kappa}\langle J\rangle dt+dW,\qquad
d\rho=\kappa(J\rho J-\{J^2,\rho\}/2)dt+
\sqrt{\eta\kappa}(J\rho+\rho J-2\langle J\rangle\rho)dW.
```

Here $dW$ is the innovation. All operators commute with the measured observable in this model.
For each interval $s=0.02$, draw $m$ from the current diagonal and draw $D=\Delta Y$ from a Gaussian of mean $2\sqrt{\eta\kappa}ms$ and variance $s$.
This samples the predictive mixture. It does not project the state onto the auxiliary draw.
The exact update of this diffusive model multiplies entry $mn$ by

```math
F_m F_n e^{-(1-\eta)\kappa (m-n)^2s/2},\qquad
F_m=\exp(\sqrt{\eta\kappa}mD-\eta\kappa m^2s)
```

and normalises by the trace. A positive diagonal filter and an average of random phase rotations preserve positivity.
The current is $D/s$. The dashed line fits a constant drift to the increments, $Y(t)/(2\sqrt{\eta\kappa}t)$.
Its noise standard deviation is $1/(2\sqrt{\eta\kappa t})$. It can lie outside the spin range and is omitted at zero signal.
The solid line is the posterior mean, which uses the preparation.

**When does the pulse analogy fail?** For the comparison pulse $\phi=\sqrt{\kappa s}/\alpha$, changing amplitude at fixed rate only changes this comparison.
At $u=N\phi/2$, the displayed relative error is $1-\sin(u)/u$, zero at the origin. Five per cent is a teaching threshold for the pole signal.
At $u\geq\pi/2$ the response reaches a turning point. Distinct imbalances can give nearly identical readings, as in **Fold the phase**.
A small error in the mean alone cannot certify Gaussian statistics or weak back action. Number states, cats and squeezed light have no coherent calibration here.
The tests decrease the pulse duration at fixed rate and check both the density and the conditional matrices against the ideal diffusive limit.
