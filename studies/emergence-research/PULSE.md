# Can a gravitational wave tell time if the detector drifts?

**One spatial harmonic can determine both area and its signed rate of change.** The result is local in a polarized vacuum $T^3$ Gowdy universe. It uses a controlled response to a pulse in the gravitational wave. Without the pulse normalization below there is an exact ambiguity, even for a continuum of observation times. This is a question about which observations determine a clock.

Take a sequence of reproducible events with marks $u$ and unknown orbit area density $t(u)>0$. The marks can be nonlinear, run either way, and have no calibrated zero or unit. For example, the same marks could come from a clock speeding up as the universe expands. The inference uses the known spatial period $2\pi$ and the model's fixed overall normalization. At the reading require $v=t'\ne0$. All results are in the **areally reduced** quantum theory. They say how to recover a missing geometric label, given access to events. They leave open how an observer selects those events from inside the constrained system.

| Available observations | What is identifiable locally |
|---|---|
| Two earlier pulse locations at one $k$, unknown constant gain in each series | $t$ and $v$, through third derivatives |
| Only pulse contrasts at one $k$, arbitrary common gain at observation and arbitrary unknown scale for each pulse location | Different increasing area histories can agree on **all** contrasts |
| Two locations per harmonic, two distinct $k$, arbitrary common gain within each pair | $t$ and $v$. Use ratios. The gains can differ across harmonics |
| One $k$, two reference locations and a pulse that can be moved, same unknown raw strength for the moving pulse, pre-pulse power | $t$ and $v$ even with arbitrary common gain. The incoming state can vary with the moving pulse location |

The two fixed reference pulses in the last row may be members of the moving family. “Arbitrary gain” means nonzero pointwise multiplication after taking second moments, common to the specified observations at a mark. All positive powers and contrasts here are ensemble expectations. The arbitrary functions need no smoothness because they cancel **before** differentiation. All differentiations below are on exact local functions. The results give neither finite-sample error bars nor a one-shot clock.

## 1. Extract a response independent of the incoming state

Write $q,p$ for one real member of the harmonic pair in raw variables. With $t$ as independent variable,
$$
 \frac{dq}{dt}=\frac{p}{t},\qquad \frac{dp}{dt}=-k^2tq,\qquad k=1,2,\ldots
$$
Let $D_k(a,t)$ have $q(a)=0,p(a)=1$. Apply the same shear $p_j\mapsto p_j+\lambda q_j$ on both real members $j=c,s$ at area $a$. Compare the raw powers later in three trials, with pulse strengths $+\lambda,-\lambda,0$. The same incoming preparation is needed within this triple. It can be unknown. In each trial the later coordinate is $x+\lambda D_k(a,t)q(a)$ with the appropriate signed strength, $x$ being the unpulsed coordinate. By the parallelogram identity,
$$
 F_a(u)=P_+(u)+P_-(u)-2P_0(u)=2\lambda^2 P_a\, D_k(a,t(u))^2.                 \tag{1}
$$
$P_a$ is the incoming raw second moment at the pulse. Odd response, free background and the unknown cross moment drop out. A background common to the three powers cancels too. A baseline power measured separately in section 4 needs its own background removed.

**Physical scope.** In scaled variables $X=\sqrt{kt}\,q$, $Y=(p+q/2)/\sqrt{kt}$ this is the shear of $Y$ by $bX$ with $b=\lambda/(ka)$. The pinned quantum construction supplies implementers on the two towers preserving the translation constraint. The finite change of one pair satisfies its summability criterion. The proof computes the power as a squared norm of a first Weyl derivative on physical vectors with those derivatives (`Ready`). No fourth moments, vacuum hypothesis or independent-mode state are used. On an invariant vector a quarter rotation of this harmonic exchanges the two real members up to a sign. Thus their radial sum has twice this expectation, and (1) holds with radial power throughout. The symmetry interpretation of the single-member formula is by this argument.

Raw access matters. A fixed raw quadratic pulse can be specified with no area in its coefficient. Programming the corresponding **scaled** pulse using an unknown $a$ would be circular. The fixed-location results tolerate unknown nonzero strengths. The moving experiment needs repeatability in raw units. These mathematical implementations do not supply an autonomous physical actuator or prove its negligible backreaction.

## 2. Two locations, one frequency, constant gains

For a mode $x(u)=q(t(u))$ the exact equation in marks is
$$
 x''=A x'-B_k x,\qquad n=v'/v,\quad r=v/t,\quad A=n-r,\quad B_k=k^2v^2.
$$
Primes now denote mark derivatives. For the two contrasts $F,G$ use the observable tests $FG\ne0$ and $L_F\ne L_G$, with
$$
 L_F=F'/(2F),\qquad C_F=F''/(2F)-L_F^2 .
$$
Since $F$ is a constant times $x^2$, these give $x'/x$ and $x''/x$. Solve two equations and differentiate the recovered function $B_k$ once.
$$
 A=\frac{C_F-C_G}{L_F-L_G},\quad B_k=A L_F-C_F,\qquad
 r=\frac{B_k'}{2B_k}-A,\qquad
 \boxed{\,t=\frac{\sqrt{B_k}}{k|r|},\quad v=tr\,}.                       \tag{2}
$$
The cancellation in $B_k$ is exact. A twice differentiable area suffices in the identity even though estimating $B_k'$ from generic traces uses third derivatives. No value for the two pulse areas enters (2).

The rank condition has content. The Wronskian of the two responses in $(q,p)$ is constant. At the second launch it is proportional to the first response there. A response has a simple zero at launch. Consequently at any positive area there are pairs of pulse locations arbitrarily close on the smaller-area side that satisfy the test. The same argument with the direction reversed works on the larger-area side. The Lean existence proof is for smaller areas. Very close launches have small signals, so existence alone is a poor design criterion.

## 3. Drifting gain and the exact ambiguity

For a pair of contrasts at $k$ form $f=F/G$ at each mark. Define
$$
 d=\frac{f'}{2f},\qquad e=\frac{d'}{d},\qquad
 J_k=\frac{e'}2-\frac{e^2+d^2}{4}.
$$
The ratio cancels any common gain. The tests are that the two values and $d$ are nonzero. For the two solution slopes $L_1,L_2$ the Riccati equations give $d=L_1-L_2$ and $e=A-L_1-L_2$. Substitution yields
$$
 J_k=B_k+A'/2-A^2/4
     = k^2v^2+n'/2-n^2/4+r^2/4.                                          \tag{3}
$$
This is half the Schwarzian derivative of a local signed square root of the ratio. The solution-ratio identity is classical. Two frequencies $k\ne l$ give
$$
 V=(J_k-J_l)/(k^2-l^2),\quad n=V'/(2V),\quad
 R=4(J_k-k^2 V)-2n'+n^2,\qquad
 \boxed{t=\sqrt{V/R},\quad v=(\sqrt{V/R})'} .                             \tag{4}
$$
Indeed $V=v^2$ and $R=r^2$. Exact cancellations allow a $C^3$ area. For generic smooth data (4) uses up to five derivatives for the date, six for the signed speed.

**Why more fixed-location contrasts may fail at one frequency.** Let $m,n_0$ be independent raw modes with $m p_{n_0}-p_m n_0=1$. On a small interval with $m\ne0$ put $z=n_0/m$. Then
$$
 z'(t)=1/(t m(t)^2)>0,\qquad D_k(a,t)=m(a)m(t)[z(t)-z(a)] .
$$
For a sufficiently small nonzero $h$, on a smaller interval the inverse function theorem gives a distinct increasing history $\chi(t)=z^{-1}(z(t)+h)$. Shift every unknown pulse and observation area by $\chi$. Then
$$
 D_k(\chi(a),\chi(t))=\rho(a)\rho(t)D_k(a,t),\qquad
 \rho(x)=m(\chi(x))/m(x).
$$
Divide the arbitrary location scale by $\rho(a)^2$ and the arbitrary observational gain by $\rho(t)^2$. Every recorded contrast is identical, even with all ordered pairs of marks. Nonzero positive gains stay positive. Arbitrary positive incoming powers can already be realized by squeezing the two real modes equally. This obstruction is specific to the contrast-only model with those unknown scales. It need not survive independently known pulse areas, a linked preparation, the separate control powers or a new kind of measurement. Lean proves the chart derivative, determinant and equality for shifted marks. Existence of the local inverse and interpretation as histories use the argument above.

## 4. One frequency with a moving pulse

Add one channel to the experiment. At each moving launch mark $u$ measure the pre-pulse power on a matched preparation. Let $w$ be the common detector gain, $P(u)$ the actual incoming power, and $\lambda\ne0$ the same **unknown** raw strength at all moving launches. Let $F$ denote the ideal first reference trace of section 2. Recorded quantities are
$$
 F_o(z)=w(z)F(z),\quad H(u)=w(u)P(u),\qquad
 T(u,z)=2 w(z)\lambda^2 P(u)D_k(t(u),t(z))^2 .
$$
Use only measured functions to compute
$$
 Q(u)=\lim_{z\to u}\frac{F_o(u)T(u,z)}
                {2H(u)F_o(z)(z-u)^2}=\lambda^2 r(u)^2 .                 \tag{5}
$$
Both occurrences of each gain and the incoming power cancel exactly. The remaining factor $F(u)/F(z)$ tends to one, and the initial derivative of $D$ with respect to $z$ is $v(u)/t(u)$. A right-hand limit gives the same answer if pulses must precede the observation. The Lean theorem uses a punctured neighborhood.

Now $Q'/(2Q)=r'/r=A$. Equation (3) recovers $V=(J_k-A'/2+A^2/4)/k^2$, and
$$
 \boxed{r=V'/(2V)-A,\quad t=\sqrt V/|r|,\quad v=tr,\quad
               |\lambda|=\sqrt Q/|r| .}                                \tag{6}
$$
The first three outputs are formalized. The last follows by substitution. Even a very irregular variation in $P(u)$ is allowed. Drifting **pulse strength** would add $\lambda'/\lambda$ to the inferred $A$. The two-frequency protocol does not incur that moving-pulse requirement.

## 5. Independent checks and failure modes

[Reproduce the checks](verification/pulse.py) using 80-digit Bessel data. The forward model propagates the full input covariance through three controls, using $D_k=\pi[J_0(ka)Y_0(kt)-Y_0(ka)J_0(kt)]/2$. The inverse fits nine equally spaced values near zero for $t(u)=1.4\pm0.75u+u^2/5+u^3/30$, $k=1,2$. Gain is $\exp(u/4+u^2/12)$ at the first harmonic, its square at the second. The moving pulse uses a separate spacing $h^5$. Values below are the larger absolute error of area and speed, in these fixed units.

| Direction and spacing $h$ | Constant gain (2) | Ignoring drift | Ratios (4) | Moving pulse (6) |
|---|---:|---:|---:|---:|
| Increasing, 0.025 | 3.45e-9 | 0.461 | 1.04e-2 | 5.59e-8 |
| Increasing, 0.003125 | 1.32e-14 | 0.461 | 2.53e-6 | 9.46e-13 |
| Decreasing, 0.025 | 2.93e-9 | 0.624 | 2.62e-3 | 7.85e-9 |
| Decreasing, 0.003125 | 1.12e-14 | 0.624 | 6.44e-7 | 6.21e-13 |

A separate chart shift changes a final area from 1.5 to 1.57001109. All 45 pairwise contrasts agree to better than $10^{-65}$ after the allowed rescaling. The analytic identity explains that agreement.

These are precision tests with no sampling noise. A derivative of order $j$ on a fixed stencil amplifies worst-case value error on the order of $h^{-j}$. The small response in (5) adds a separate inverse-square sensitivity. The moving-pulse benchmark uses extremely fine separations solely to test the algebra. A credible finite experiment must first bound precision, distinguishability near a zero, and bias from the actuator, readout and clock resolution.

## 6. Prior work and proof map

* [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006) supply the scaled field description and unitary quantization. [Torre](https://arxiv.org/abs/gr-qc/0206083) analyzes the earlier quantization and its observables. The raw equation, Wronskian, canonical scaling, linear response of a sheared oscillator and parallelogram law are ingredients with prior history.
* The quotient of solutions and its Schwarzian are standard [Eremenko, section 1.1](https://www.math.purdue.edu/~eremenko/dvi/schwarz2.pdf). Inferring geometry from detector correlations or rapid couplings has direct precedents [Perche and Martín-Martínez](https://arxiv.org/abs/2111.12724) and [Perche and Shalabi](https://arxiv.org/abs/2202.11108). Those papers address local geometry using fields on spacetime. Here a mode of the gravitational field itself supplies the response in a symmetry reduction.
* The specific candidates for comparison with further prior work are (2), the matching rescaling obstruction, (4), and the raw scan normalization (5)–(6) in this model. The literature search establishes no priority claim. The related [mean metric change](CLOCK-GEOMETRY.md) method uses a different observable with a different rank requirement.

| Lean source | Result |
|---|---|
| [Dial](verification/GowdyDial.lean.in), [Reconstruction](verification/GowdyReconstruction.lean.in) | Chain rule and inverse from two squared solutions |
| [Kick](verification/GowdyKick.lean.in), [KickClock](verification/GowdyKickClock.lean.in), [Available](verification/GowdyAvailable.lean.in) | Implementation, exact contrast, `single_wave` and rank availability |
| [Riccati](verification/GowdyRiccati.lean.in), [Shape](verification/GowdyShape.lean.in), [TwoWaves](verification/GowdyTwoWaves.lean.in) | Drift cancellation, differential identity and `two_waves` |
| [Ambiguity](verification/GowdyAmbiguity.lean.in) | `chart_deriv` and `indistinguishable` |
| [Triangle](verification/GowdyTriangle.lean.in), [SelfClock](verification/GowdySelfClock.lean.in) | Raw pulse factors, diagonal limit and `scanned_clock` |

[Verification scope](VERIFICATION.md) · [Overview](README.md)
