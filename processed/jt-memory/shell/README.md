# A self-gravitating observer made of angular fields

**Result in a reduced theory.** Two physical angles on the observer display a difference between a coherent source and an unread projection. At a black hole horizon the equal-prior score for reading just whether the two angles align exceeds **59.54%**. An ideal two-level observable exceeds **64.99%**. The observer's marginal on its two-level subspace is maximally mixed at the reference section. The same intrinsic fields carry the signal across a finite band of radii. We obtain a permanent asymptotic phase in a second, horizonless solution. A detector restricted to the isolated rest-energy algebra is always blind.

The derivation has three distinct levels. The circular gravitational matching and gravitationally dependent masses are classical. The quantum calculations are exact **within a specified quantization after reduction**. The position of an internal field is a candidate display. No auxiliary apparatus is shown to latch its value automatically. There is no claim of quantizing all Jackiw–Teitelboim (JT) geometries or deriving this observer from the old, free bulk scalar.

## 1. What produces the coupling?

Use a nonrotating circular metric in three dimensions, with negative cosmological constant, curvature radius one, circle coordinate $\varphi$ of period $2\pi$ and positive radius $r$,
$$
ds_3^2=g_{\mu\nu}dx^\mu dx^\nu+r^2d\varphi^2 .
$$
The volume factor is $r\sqrt{-g}$ and $R_3=R_2-2\Box r/r$. Integrate the Einstein action over the circle, retaining the corresponding extrinsic-curvature boundary terms. The bulk becomes
$$
I_{\rm JT}=\frac{1}{2\kappa}\int\sqrt{-g}\,r(R_2+2),\qquad \kappa=4G_3 .
$$
Thus the dynamical radius **is** the JT dilaton. See [Achúcarro and Ortiz, Eqs. (6)–(9)](https://arxiv.org/pdf/hep-th/9304068#page=4). This sector has no angular flux. In a vacuum region of mass parameter $c$ one can use $f_c=r^2-c$ with line element $-f_c dT_c^2+dr^2/f_c$. No value or difference of the $T_c$ is an input to the test.

Add a circular timelike sheet. In the reduced spacetime this is a material worldline. Its induced geometry has the form $-N^2d\lambda^2+r^2d\varphi^2$ for arbitrary labeling $\lambda$. Put independent, homogeneous, periodic scalar fields $q_i$ on the sheet. Take ordinary massless kinetic terms, absorbing the angular integral into positive constants $I_i$. This gives
$$
I_{\rm sheet}=\int d\lambda\sum_i\frac{I_i r}{2N}(q'_i)^2
=\int\left(\sum_i p_i\,dq_i-\frac{J}{r}N\,d\lambda\right),
\qquad J=\sum_i\frac{p_i^2}{2I_i}.
$$
The second expression uses $p_i=I_i r q_i'/N$. Each $p_i$ is conserved. The instantaneous rest mass is $J/r$. The energy per unit circumference and pressure are both $J/(2\pi r^2)$. There is no interaction between the different angles in this action, no switched potential and no assigned angle or ready state. The factor $1/r$ is forced by the kinetic term and circle volume. In two-dimensional language this matter couples explicitly to the dilaton. It also sources curvature on its worldline. The assumption of a ring and its field content is extra physical input.

Use this as a symmetry-reduced mechanics. Homogeneity gives a consistent classical stress with no angular flux. Quantizing this truncation omits nonzero angular modes, their vacuum stress, anomalies, and possible entanglement with shape fluctuations. Treat the angle shifts as global symmetries. The observable below is invariant under a common shift of the two angles. Gauging each shift separately would exclude it.

## 2. Solve for the observer and its backreaction

Use interior and exterior vacuum mass parameters $m,b$ with $b>m$. Put $v=r'/N$, $\Delta=b-m$, $j=\kappa J$, and use a common normal pointing from interior to exterior. Write the signed normal derivatives of $r$ as $\beta_-,\beta_+$. The timelike junction conditions give
$$
\beta_-^2=v^2+r^2-m,\quad \beta_+^2=v^2+r^2-b,\quad
\beta_- - \beta_+=j/r .
$$
The last relation follows from the circumference equation $8\pi G_3r\,\rho=\beta_- -\beta_+$. The derivative of this jump gives the pressure equation. See [Mann, Oh and Park, Eqs. (2.11)–(2.17)](https://arxiv.org/pdf/0812.2297#page=6) with zero spin. The field choice and readout here are additional to that work.

For $j>0$, the unsquared solution and radial constraint are
$$
\beta_\mp=\frac{\Delta r}{2j}\ \pm\ \frac{j}{2r},
\qquad v^2=A r^2+B+\frac{D}{r^2},\quad
A=\frac{\Delta^2}{4j^2}-1,\quad B=\frac{b+m}{2},\quad D=\frac{j^2}{4}.
$$
The upper sign belongs to the interior. Positive exterior normal requires $j^2/r^2<\Delta$. This will be checked, including just inside the horizon. For $A>0$, $m,b>0$, $v$ cannot vanish. No self-restoring bounce is available on this black hole branch.

### A check directly from the action

Here is a local derivation of the radial momentum to fix the normalization of the quantum phase. In the common exterior chart let $\eta_c=\operatorname{arsinh}(v/\sqrt{f_c})$ and use the positive normals. Write a dot for the invariant derivative $N^{-1}d/d\lambda$ only in this derivation. On a vacuum face with common outward-increasing normal,
$$
K_c=\frac{\dot v+r}{\beta_c}=\dot\eta_c + r\dot T_c,\qquad
\dot T_c=\beta_c/f_c .
$$
Hence $rK_c=\frac{d}{ds}(r\eta_c)-v\eta_c+\beta_c+c\dot T_c$ with $ds=N\,d\lambda$. The vacuum bulk integrand vanishes. Subtract the two faces, cancel the endpoint boost terms by the corner prescription and drop the fixed-mass exact differentials $c\,dT_c$ in the fixed-mass variational principle. The reduced action has sheet canonical terms and coefficient of $N$ given by
$$
\frac{F}{\kappa}-\frac{J}{r},\qquad
F=\beta_- -\beta_+ + v(\eta_+-\eta_-) .
$$
The derivative $F_v=\eta_+-\eta_-$, since $\partial_v\eta_c=1/\beta_c$. Varying $N$ gives $F-v F_v=j/r$, exactly the unsquared junction. The $r$ equation gives $K_- -K_+=-j/r^2$, which also follows by differentiating the energy jump. Keeping a globally constant-curvature metric through the sheet would miss this equation.

The momentum in this chart is $P_r=(\eta_+-\eta_-)/\kappa$. For the decreasing-radius branch set $w=|v|$. Discard the common, fixed-mass radial gradient $\log(f_b/f_m)/(2\kappa)$ to use its regular representative
$$
P(r,j)=\kappa^{-1}\log\frac{\beta_-+w}{\beta_++w}.
$$
It extends smoothly to the band used here. One can verify the continuation using $P_j$ and the field equations without a logarithm of a negative $f_c$. A common radial gradient has no effect on any memory phase. At fixed $r$, $\partial_j\beta_-=-\beta_+/j$, $\partial_j\beta_+=-\beta_-/j$ and $\partial_j w=-\beta_-\beta_+/(jw)$. Consequently
$$
\boxed{\partial_j P=\frac{1}{\kappa r w}},\qquad
-\partial_{p_i}P=-\frac{p_i}{I_i r w}=\frac{dq_i}{dr}.
$$
The last equality is an independent check from the sheet equations. On the opposite branch the sign reverses. In either case the calculation eliminates the arbitrary worldline parameter. It never sets a flight duration.

## 3. Quantize a single monotone branch

Fix both masses and use the angular data at a common $r$ as reduced coordinates. On this section $dr=0$, so the reduced canonical form is $\sum_i dp_i\wedge dq_i$. The momenta conjugate to the two fixed mass parameters are quotiented out in this description. For the chosen component only, solve the radial constraint for $P_r$ **before** quantizing. The first-order equation
$$
(-i\hbar\partial_r-P(r,\hat j))\Psi=0
$$
is diagonal on angle harmonics, $p_i=\hbar n_i$ for integral $n_i$. Take the ordinary angular inner product at any section. Each mode has unit-modulus transport $\exp(i\int P\,dr/\hbar)$, so the inner product is independent of the section. Evaluating a bounded angle effect by this identification and pulling it back gives an operator on solutions. It preserves $m,b$ but changes the accompanying radial momentum if it changes $j$. This gravitational adjustment is what is meant by a **dressed** observable here.

This quantization choice is substantive. It has no operator ordering problem between the commuting momenta and $r$. It does not prove equivalence to quantizing a two-branch unsolved constraint, or rule out quantum corrections to the reduced Hamiltonian. No extra sector-dependent endpoint phase is supplied. Angle coordinates come from the same sheet fields on both sections. A geometry-only rephasing common to all $j$ cancels. A redefinition depending jointly on marker and memory would change the physical display.

### The phase is determined

Let $u=1/r$, $\epsilon=\kappa\hbar$, and $u_0<u_1$. Give the two memory modes actions $L,H$ in units of $j$, and let the marker add $d$. From the exact derivative of $P$ the magnitude of the relative phase is
$$
\boxed{\theta(d)=\frac{1}{\epsilon}\int_L^H dz\int_{u_0}^{u_1}
\frac{du}{\sqrt{W(z+d,u)}}},\qquad
W(j,u)=\frac{\Delta^2}{4j^2}-1+B u^2+\frac{j^2}{4}u^4 .
$$
Here $W=w^2/r^2$. Using the finite difference between levels avoids substituting one classical trajectory for two different quantum components. The gravitational response is strictly nonseparable. For $0<j<k$,
$$
W(j,u)-W(k,u)=
\frac{(k^2-j^2)(\Delta^2-j^2 k^2 u^4)}{4j^2 k^2}>0
$$
where $k^2u^2<\Delta$. Thus increasing the marker action strictly increases the memory phase on every positive-width band in this regime. A fixed prescribed path would instead give the additive phase $-J\int ds/r$ in units of $\hbar$, and the marker-dependent part would cancel. The signal uses the self-consistent gravitational constraint and the common geometric sections. It cannot be attributed to the local metric curvature of either vacuum patch.

This also identifies a limitation. At fixed exterior and interior mass the radial momentum already covaries with the sheet contents. One cannot impose identical trajectories independently and retain this effect. If one compares data at equal accumulated $\int ds/r$ instead of equal geometric radii, the common conformal motion alone cannot distinguish the alternatives. The model is relational in an essential way.

## 4. An internal display with no reference clock

Use two memory angles. Write $\alpha=\kappa\hbar^2/(2I_1)$ and $\beta=\kappa\hbar^2/(2I_2)$. Use the modes $|1,2\rangle,|2,1\rangle$. They have a common total shift charge 3 and gravitational actions $\alpha+4\beta=L$, $4\alpha+\beta=H$. Choose
$$
\alpha=(4H-L)/15,\qquad \beta=(4L-H)/15 .
$$
These are positive for $L<H<4L$. The unequal inertias matter. Equal ones make the phase difference vanish. For the marker, a separate pair of angles on the sheet with modes $|0,0\rangle,|1,-1\rangle$ realizes actions $0,d$ by choosing their two positive coefficients to sum to $d$. The marker total shift charge is zero on both alternatives. No momentum in this construction is rotation of the physical ring.

Let $Z_A$ assign $+1,-1$ to the two marker modes, and $X_A$ exchange them. For memory let $X_M$ assign $+1,-1$ to the low and high modes and $Z_M$ exchange them. On the reference section use the two candidate density operators
$$
\rho=\tfrac14(I+c Z_A Z_M)(I+t X_A X_M),\quad
\rho_{\rm proj}=\tfrac12(\rho+X_A\rho X_A),\qquad c=t=3/5 .
$$
This is the logical [parity source](../record/README.md). All four eigenvalues are strictly positive, both one-bit marginals are exactly $I/2$, and the sign $X_M$ predicts $X_A$ with 80% reliability. The entire joint distribution of the sheet momenta, and hence the classical distribution of boosts, is identical under both hypotheses. The marker projection leaves the $t$ term and removes the $c$ term and its product with $t$. It is an unread measurement of the superposition sign. As a map on solutions it must change the radial momentum together with the marker. A naked marker flip at fixed velocity is generally inconsistent.

After the radial identification, the signed memory $Z_M$ has mean $c[\cos\theta(0)-\cos\theta(d)]/2$ or zero. The ideal score is
$$
P_{\rm mode}=\tfrac12+\tfrac c8[\cos\theta(0)-\cos\theta(d)] .
$$
No axis is optimized as a function of the phase. There is also a simpler, intrinsically defined binary property of the sheet,
$$
Q=\operatorname{sgn}\cos(q_1-q_2).
$$
Both angles are local at the same event. This observable is invariant under changing the common angle origin and needs no angular oscillator outside the observer. The positive effect integrates over a semicircle of the relative angle. Its diagonal matrix elements in the code are $1/2$ and its off-diagonal ones are $1/\pi$ by the first Fourier coefficient. Compression of $Q$ therefore gives $(2/\pi)Z_M$. The score using **only the sign of the alignment** is
$$
\boxed{P_{\rm align}=\tfrac12+\tfrac{2}{\pi}(P_{\rm mode}-\tfrac12)} .
$$
It is a coarse position measurement on the full angular fields. It need not preserve the two-level subspace. If only a subspace with positive speeds is retained, use the compressed positive effect, whose probabilities agree. The charge-compatible relative sign changes $J$ because the inertias differ. It does not commute with the isolated sheet energy. Reading just the individual momentum populations, or restricting reports to commute with the full $J$, erases the signal exactly, since the transfer is a function of $J$. Unknown uniform offsets of the relative phase also erase it. A permanent secondary register performing a physical measurement is outside this action.

## 5. A black hole, with both masses fixed

All numbers are dimensionless in units of the curvature radius. Set
$$
m=0.016,\quad b=0.16,\quad \epsilon=10^{-6},\quad
L=0.0009995,\quad H=0.0010005,\quad d=0.0586.
$$
The two candidate states have the same black hole interior mass parameter and the same total exterior energy. All action values satisfy $0<2j<\Delta$, and $j^2u^2<\Delta$ up to $u=2.75$. The exterior horizon radius is $\sqrt b=0.4$. Compare a large-ring section $r=40$ with the section where the exterior null expansion vanishes, $u=2.5$. This labels the outer marginal surface locally. No definition using an entire future history is needed.

The following strict lower bounds use the same fixed decision rule in both orientations. The signs of both phases may reverse, but their cosines do not.

| Sections | Ideal mode | Local alignment |
|---|---:|---:|
| $u_0=0.025,\ u_1=2.5$ | 64.99% | 59.54% |
| Every $0\le u_0\le 0.05,\ 2.25\le u_1\le2.75$ | 64.6% | 59.3% |

The endpoint $u_0=0$ means a limit. The band includes all finite reference radii $r\ge20$ and all report radii from $4/11$ to $4/9$. No external control switches a coupling at either surface. These are conditional distributions, with the candidate joint correlations specified on one geometric section. Moving both the hypothetical projection and the report to the **same** section removes the difference by partial trace. An unknown placement of the projection is a different statistical model. Specifying conditional data is a boundary condition, even in a stationary calculation.

**Proof of the enclosures.** At the horizon the low phase lies between 0.034360 and 0.034395 radians, the high phase between 3.141519 and 3.142851. For the whole band the intervals are [0.030542, 0.038217] and [2.852722, 3.417427]. [check.py](check.py) bounds the entire $j$ interval, uses the extremal integration limits and left and right rectangular sums in $u$ for the monotone integrand, encloses square roots by integer arithmetic, and applies $1-z^2/2\le\cos z$. Here $H-L=\epsilon$. The independent [Horizon.lean](Horizon.lean) proof integrates two coarser envelopes and then averages over the full difference of actions. It proves at least **64.4%** and **59.1%** directly for the displayed horizon integrals. No numerical quadrature is an input to those Lean results.

**Can the same display still remember something else?** Keep the black hole and memory parameters. Use the [old-fact source](../record/README.md) with correlations $r_{\rm old}=c=0.48$ and a spectator truth $B_{\rm old}$, independent of the marker. Take $d=0.0386195$. The high phase lies in [1.570688, 1.570908]. The alignment sign predicts the old fact with probability $1/2+0.48/\pi$ at the reference section. At the horizon its agreement is above **57.6%** under either hypothesis. That very same sign distinguishes the new alternatives with success above **53.8%**. The exact rational bounds use $|\cos y|\le |y-\pi/2|$ and the two formulas for the sums and differences of cosines. The spectator can be a degenerate internal label. Its truth is used only to score retention. This example is classical in the logical $Z$ basis and uses a specified disturbance from projection.

**What is persistent?** The two angles ride on the same material sheet and retain a nonzero contrast across the stated radial band. This is stronger than routing an incoming field into an observation port. There is no stationary latch on the black hole branch. The sheet continues inward in one orientation. We have not extended its quantum model to a physical singularity.

## 6. A full scattering comparison without a chosen endpoint

There is a second solution where the comparison is between the two large-radius ends of the same regular turning branch. The cost is explicit. For $A>0$, a positive turning radius requires $B<0$, hence a negative interior mass when $b>0$. Set $m=-a$, $a>b>0$, and
$$
\sqrt{ab}<j<(a+b)/2,\quad D_0=\sqrt{j^2-ab},\quad
4A R_\pm^2=a-b\pm2D_0 .
$$
The orbit $r\ge R_+$ has a simple turning point. The unsquared exterior normal is positive there and throughout the branch. At the turn $R_+^2-b=\beta_+^2>0$. Thus the putative exterior horizon is excised. The negative-mass interior used below has a conical center and requires corresponding central source or boundary data. It is **not a black hole**.

The phase derivative integrated over the two legs is
$$
\Theta(j)=2\int_{R_+}^\infty
\frac{dr}{\sqrt{A(r^2-R_+^2)(r^2-R_-^2)}} .
$$
In the exterior rapidity convention $P_r$ vanishes at the turn. The moving lower endpoint supplies no term when differentiating the two-leg action. The integrable turning singularity can be regularized by $t=R_+/r=\sin z$. The omitted large-radius tails decay as $O(1/r)$ uniformly on compact action intervals strictly inside the scattering regime. The angular fields approach limits. This is phase storage, without dissipation.

With $x=\sqrt{a-b+2D_0}$ and $y=2\sqrt{D_0}$ the number of turns is
$$
\frac{\Theta(j)}{2\pi}=\frac{2}{\pi}\int_0^{\pi/2}
\frac{dz}{\sqrt{x^2\cos^2 z+y^2\sin^2 z}}
=\frac{1}{\operatorname{AGM}(x,y)} .
$$
Here AGM is the arithmetic–geometric mean. For completeness, change angle to $z+\arctan((y/x)\tan z)$, which runs from 0 to $\pi$. Writing $D_z^2=x^2\cos^2z+y^2\sin^2z$, the derivative is $1+xy/D_z^2$. The denominator at the new angle with parameters $((x+y)/2,\sqrt{xy})$ is $(x+y)(x\cos^2z+y\sin^2z)/(2D_z)$. Symmetry about $\pi/2$ gives the same integral. Iteration traps the answer between reciprocals of the two means. This derivation uses the **complementary** elliptic modulus in the arithmetic–geometric mean.

Choose $a=0.149,b=0.001$, $\epsilon=10^{-6}$, memory endpoints $0.032533\pm\epsilon/2$ and marker increment $0.027467$. Label the larger marker action by $Z_A=+1$ in this example. The full phase differences, divided by $2\pi$, are in [2.000447, 2.000461] and [2.499988, 2.500017]. Endpoint interval propagation through five iterations bounds every intermediate action. The ideal and alignment scores exceed **64.999%** and **59.549%** respectively.

The classical integral follows from the junction. For the quantum interpretation in this paragraph we quantize the reduced scattering map in conserved actions using the two-leg generating phase and a common reflection phase. This is exact for that choice. A quantization allowing penetration of the forbidden region or a channel-dependent reflection correction need not give that phase. The monotone black hole calculation needs no turning-point matching.

## 7. Audit and interpretation

- [Junction.lean](Junction.lean) verifies the boundary and lapse identities, pressure, normal reconstruction, inverse-radius equation, roots, no-bounce theorem and rapidity slope reductions. Its interior mass convention is $m=-a$.
- [Display.lean](Display.lean) verifies the angular energy, level construction, Fourier integral, strict separation, regular momentum derivative and two changes of algebraic variables.
- [Horizon.lean](Horizon.lean) verifies the nested integral bounds and decision inequalities. Its function argument named $m$ denotes the marker increment $d$. The two geometric masses are numerical constants in that file.
- [check.py](check.py) verifies the tighter rational bounds independently. The quoted decimal bounds on $\pi$ are those of Mathlib's [real pi bounds](https://github.com/leanprover-community/mathlib4/blob/v4.24.0/Mathlib/Analysis/Real/Pi/Bounds.lean).

The model derives a coupling and a change in the distribution of an internal position. It assumes the relative field value is a physical display on a radius section. If gravity or an environment retains an independent, inaccessible record of the different momenta, tracing it out can destroy the phase. If operations must commute with the isolated rest energy, the angular display is excluded. The commuting-only answer is 50% even if arbitrarily many extra stationary reference modes with the same $1/r$ coupling are included. The source's old correlation is also essential. A fully mixed independent pointer cannot gain a signal from these conditional phases.

The calculation assumes Lorentzian causal structure and a regular part of a gravitational solution. It requires neither an external time coordinate to run a gate nor an initially blank memory. It does not show that a measurement produces spacetime, or that a fundamental collapse has occurred.

## 8. A witness robust to unknown old memory

The preceding comparison used the same source and its pinched version. Here is a stronger test. Keep the unprojected parity source. Let the other hypothesis be **any** state on the two encoded systems satisfying $X_A\sigma X_A=\sigma$. This includes the result of the projection on a completely unknown joint state, even with old entanglement and unobserved spectator registers. The latter must not modify the phase law. The two $Z_A$-diagonal blocks of $\sigma$ must agree. They are each half the unknown memory marginal. For its transverse Bloch coordinates $z,w$ with $z^2+w^2\le1$, the ideal mean has the form
$$
g=z\,\frac{\cos x+\cos y}{2}+w\,\frac{\sin x+\sin y}{2},\qquad
x=\theta(0),\quad y=\theta(d).
$$
The norm of that pair of coefficients gives the sharp bound
$$
|g|\le\left|\cos\frac{x-y}{2}\right|
\le\frac{|x-(y-\pi)|}{2}.
$$
Pure memory pointing along the pair of coefficients attains the first bound when nonzero. At opposite rotations **every** projected state gives a fair alignment sign. The cancellation does not use a blank, an unbiased old bit, or even the same old bit on the projected side.

The rational horizon enclosure gives $|x|\le0.0344$, $|y-\pi|\le0.0013$, hence $|g|\le0.01785$. The specified coherent source has mean at least $(3/10)(2-(0.0344^2+0.0013^2)/2)$. The worst-case equal-prior score with the same fixed answer rule is above **64.54%** for the ideal mode and **59.25%** for the alignment sign. [Witness.lean](Witness.lean) proves the inequalities from these phase bounds. In a distributional test a measured sign mean whose magnitude exceeds $(2/\pi)\,0.01785$ rules out this whole projected family, conditional on the calibrated model and exact probabilities. This does not give a conclusive verdict on a single draw or exclude a different microscopic model.

There is no converse uniform result over **all** coherent sources. For instance the earlier single-marker state with difference proportional to $Z_A\otimes I_M$ has coherence in the $X_A$ basis but its memory marginal is unchanged under every controlled rotation. Arbitrarily weak coherences are another obstruction. This observer is a witness of particular correlations, not a universal collapse detector.

### Can the dilaton itself be the projected clock?

On a monotone branch each momentum coefficient obeys a nonvanishing transport multiplier $c(r_2)=U(r_2,r_1)c(r_1)$. Multiplying a solution by $f(r)$ gives another solution only if $f(r_2)=f(r_1)$ whenever a coefficient is nonzero, by cancellation. The last theorem in [Witness.lean](Witness.lean) is this step. A sharp bin of the absolute radius is not a projection within this space of solutions. A multiplier-valued unread measurement preserving the solution space branchwise must also be trivial there. This is a precise obstruction to treating our material test as an absolute-clock collapse experiment. Relative questions about fields at fixed radii are well defined. Changing the space of solutions or coupling an additional detector requires a new calculation.
