# Quantum measurement theory

In the [lab](https://tonyxtyan.github.io/QMKit/demo/quantum-measurement/), try **Resolve two wells**. The atoms are all on the left and all on the right in superposition.
A pulse acquires opposite phases in the two branches. Look at **Before** and **Coupled**. Where did the fringes on the sphere go?
Press **Measure y**. **Compare** aligns the atomic spheres, the optical maps and the readings for that pulse. Pick a single stage to enlarge it. Each further press sends fresh light through the atoms left by the previous reading.

Try **One photon** next. The sphere turns, yet the distribution of readings tells you nothing about which well is occupied.
A number state only acquires a phase, which cancels from its quadrature density.
**Rewind** restores the original state and random draws. Repeat the presses to replay them. For a reproducible automatic sequence choose **Pulse train** and set the seed under advanced settings.
Changing a physical preparation, coupling or detector efficiency starts a new run. Changing the view or optical window keeps the record. In **Continuous**, the amplitude under **Set light** affects only the comparison pulse, so the clock, state and random stream continue.

The two-mode setting takes inspiration from [Zhu, Mehdi, Hope and Haine (2025)](https://doi.org/10.1103/PhysRevA.111.013104)
([preprint](https://arxiv.org/abs/2408.17092)). Here we isolate the measurement. There is no tunnelling, interaction between atoms, thermal bath or feedback.
For control see [Measurement and feedback](feedback.md).

## Keyboard and exports

Focus the sphere and use the arrow keys to rotate it. Activate **Measure y** with Enter or Space.
The lab announces the reading and conditional spin mean for a manual pulse. The readouts remain available when playback is paused.

Choose **Save observed record (CSV)** in the saving controls to keep the actual outcomes before changing preparation or rewinding.
Pulse rows contain the pulse index and measured quadrature. Continuous rows contain the step, time, instantaneous and averaged currents,
conditional mean and record estimate. The estimate is blank at zero signal.
The standard **Numbers** export instead simulates a time grid from the settings. It cannot recover manual clicks.
A settings link starts a new record.

## What the pulse measures

Use $\hbar=1$ and a chosen unit of time. With $N$ atoms, index $i$ denotes $|N-i,i\rangle$ in left and right order.
The Schwinger spin has $j=N/2$, $J_+=a_L^\dagger a_R$, $J_-=J_+^\dagger$ and $J_z=(n_L-n_R)/2$ with eigenvalues $m=j-i$.
A spin coherent state puts each atom in the same superposition with amplitudes $\cos(\theta/2),\sin(\theta/2)$.
The cat adds the states at $\theta$ and $\pi-\theta$ with equal sign and normalises. At the equator they coincide. The NOON state adds the two poles.

For light, $x=(b+b^\dagger)/\sqrt{2}$ and $y=(b-b^\dagger)/(i\sqrt{2})$. Each has vacuum variance $1/2$.
The even cat adds coherent states of real amplitudes $\pm\alpha$. The squeezed coherent probe is $D(\alpha)S(r)|0\rangle$, with real displacement applied after squeezing.
Before truncation its mean photon number is $\alpha^2+\sinh^2 r$. Its centre is $(\sqrt{2}\alpha,0)$ and its variances in $x,y$ are $e^{-2r}/2,e^{2r}/2$.
Set $\alpha=0$ for squeezed vacuum or $r=0$ for coherent light.
With optical coefficients $c_k$, the negative interaction energy gives a **positive** phase,

```math
H=-\lambda J_z b^\dagger b,\qquad U=e^{+i\phi J_z b^\dagger b},\qquad
\phi=\lambda t,\qquad |u_m\rangle=\sum_k c_k e^{i\phi mk}|k\rangle.
```

The joint density has optical blocks $\rho_{mn}|u_m\rangle\langle u_n|$. Tracing the light multiplies each atomic entry by
$\langle u_n|u_m\rangle$. Tracing the atoms gives $\sum_m\rho_{mm}|u_m\rangle\langle u_m|$.
Populations are unchanged if the result is ignored. For coherent light the overlap is $\exp[\alpha^2(e^{i\phi(m-n)}-1)]$ before truncation.

Under **Prepare atoms**, **Remove rotation** applies $e^{-i\phi\bar n J_z}$ per pulse, where $\bar n$ is the mean photon number in the retained, normalised probe.
This replaces $k$ by $k-\bar n$ in the phase. Every atomic update is diagonal in the same basis, so the rotations commute with the measurement.
For pulse $q$, **Before** includes $q-1$ corrections and **Coupled** and **Measured** include $q$. Switching frames keeps the record and the reduced light unchanged.
A number state gives exactly zero residual rotation. With fluctuating photon number the backaction remains, including any nonlinear phase beyond the mean shift.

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
The lab supports 1 to 100 atoms. The angular grid has at least four samples per period of the finest NOON fringes. Enlarge a single stage to inspect them.
Red marks positive values and blue marks negative values. Brightness shows magnitude on a compressed scale. Negative Wigner values describe interference and cannot be sampled as probabilities.

The pulse evolution is exact in the retained basis. The lab keeps levels zero through one less than **Optical levels**, then normalises.
The omitted weight is one minus the retained norm squared. The interaction preserves photon number. Above $10^{-5}$ the lab warns to increase the cutoff.
For coherent and even cat probes the amplitude ranges from 0.2 to 6. Above 2.5 the minimum optical window and cutoff rise with amplitude.
At $\alpha=6$ the coherent peak lies at $x=6\sqrt{2}$ and the photon count has mean 36. The lab retains at least 86 levels and allows up to 96.
The squeezed coherent probe allows $0\leq\alpha\leq6$ and retains at least 64 levels. Check stability by increasing the cutoff.
At $\alpha=6$ and $r=-1.2$, even 96 levels omit about 1.1% of the probability. Reduce the amplitude or squeezing in that regime.
Sampling uses point values with spacing 0.05 on $[-16,16]$ and renormalises their weights. This approximates ideal detection, with no averaging over a detector pixel.
The optical map crops the plane and interpolates radial functions. The numerical tests compare its marginal to a shifted vacuum density.

## Inferring the imbalance

The pulse histogram uses the **same** conditional update as the sphere. For each grid reading $y$, compute the estimator
$\widehat m(y)=\operatorname{Tr}(J_z\rho'(y))$. Add the normalised Born weight of that reading to the bin containing $\widehat m(y)$.
The 41 bars span $[-N/2,N/2]$ and sum to one. They describe the possible conditional means given the current preparation and history.
A Fock input produces a single occupied bin even with a noisy detector. Red marks the actual reading and its estimate.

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
The thin trace shows the instantaneous current for each **finite** step. The solid trace averages up to ten samples:

```math
I_k=\frac{Y(ks)-Y((k-1)s)}{s},\qquad
\overline I_k=\frac1L\sum_{j=k-L+1}^k I_j,\qquad L=\min(10,k).
```

The first time tick is $s$ and the last is $ks$. A lone sample has one tick. Smoothing changes only the display.
In the spin plot the dashed line fits a constant drift to the increments, $Y(t)/(2\sqrt{\eta\kappa}t)$.
Its noise standard deviation is $1/(2\sqrt{\eta\kappa t})$. It can lie outside the spin range and is omitted at zero signal.
The solid spin line is the posterior mean, which uses the preparation.
The density beside the current predicts the **record estimate** across independent runs at the displayed time.
Given a conserved value $m$, the integrated record is Gaussian. With $w_m$ the initial populations,

```math
p(\widehat J_z=u\mid t)=\sum_m w_m\,\frac{e^{-(u-m)^2/(2\sigma_t^2)}}{\sqrt{2\pi}\sigma_t},
\qquad \sigma_t^2=\frac{1}{4\eta\kappa t}.
```

Red marks the estimate for this run. The plot includes four standard deviations on either side of appreciably occupied components and expands for the observed estimate.
At zero time or zero signal there is no drift estimate.

**When does the pulse analogy fail?** For the comparison pulse $\phi=\sqrt{\kappa s}/\alpha$, changing amplitude at fixed rate only changes this comparison.
At $u=N\phi/2$, the displayed relative error is $1-\sin(u)/u$, zero at the origin. Five per cent is a teaching threshold for the pole signal.
At $u\geq\pi/2$ the response reaches a turning point. Distinct imbalances can give nearly identical readings, as in **Fold the phase**.
A small error in the mean alone cannot certify Gaussian statistics or weak back action. Number states, cats and squeezed light have no coherent calibration here.
The tests decrease the pulse duration at fixed rate and check both the density and the conditional matrices against the ideal diffusive limit.

## Three different questions about one pulse

**Is the mean linear?** The pole mean error above compares a position on the detector with its linear prediction. It does not measure the overlap of two distributions.

**Can one reading tell the poles apart?** Suppose the atoms are all left or all right with equal prior probabilities.
Pick whichever hypothesis makes the observed $y$ more likely. The success probability is
$`\tfrac12\int\max(p_L(y),p_R(y))\,dy`$ in the continuum. The lab uses the two normalised grids.
For untruncated coherent light both densities have variance $1/2$ and opposite means.
With $\Phi$ the standard normal cumulative distribution the answer is $\Phi(2\alpha|\sin u|)$.
In **Resolve two wells** ($N=6$, $\alpha=2$, $\phi=0.4$) this gives 99.99%.
In **Fold the phase** ($N=8$, $\alpha=1.5$, $\phi=0.79$) it gives only 52.20%, since $u=3.16$ is close to $\pi$.
This is a fixed binary decision task. The actual preparation and previous readings can give different priors.

**How much does the unread state differ?** In **Continuous** the NOON trace distance compares two predictions after one interval for the same initial NOON state,
even when the live preparation differs. Ignore the reading and compensate the mean atomic rotation. Write $v=N\phi$.
For an ideal coherent pulse without a cutoff and the diffusive model, respectively, the factors multiplying the corner coherence are

```math
C=\exp[\alpha^2(\cos v-1+i(\sin v-v))],\qquad G=\exp[-\kappa s N^2/2].
```

The initial coherence is $1/2$. Only the two conjugate entries change, so the difference has eigenvalues $\pm |C-G|/2$ and trace distance $|C-G|/2$.
Ignoring the outcome removes dependence on efficiency. For $N=12$, $\alpha=1.5$, $\kappa=0.90$ and $s=0.02$, the mean error is 4.73%.
Yet $C=0.279355-0.130725i$ and $G=0.273624$, giving distance 0.06543.
This measures the difference between the finite pulse and its continuous approximation on this input. It is neither the error of the diffusive solver nor a bound for every state.
