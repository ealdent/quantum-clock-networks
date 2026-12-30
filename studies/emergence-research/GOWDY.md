# Can a gravitational wave report two unknown areas?

**In the polarized Gowdy model, yes, at the level of probability laws.** Prepare one fixed Gaussian in scaled variables and record one comparison per harmonic. The probabilities determine the ordered pair of areas at preparation and observation, except when the areas are equal. A zero interval gives the same law at every starting area. There is no prior assumption about which area is larger.

Example: two intervals can differ in duration by a full $\pi$ yet have the same signal at orders $k^{-2}$ and $k^{-4}$ at every sufficiently large integer harmonic. The first difference in their comparison probabilities is about $49.46524/k^6$. This is a particularly poor way to distinguish them experimentally. The first harmonic alone has a probability gap about $0.007302$.

This is an inverse problem for a gravitational field. The classical reduction supplies a geometric clock and the quantum theory supplies evolution with respect to that clock. What the inverse theorem adds is a way to infer **both missing labels** from fluctuations, even after discarding the field's phase and the momentum data. It also identifies where an external choice of slice still enters the statement.

## The experiment and its limitations

Take the polarized vacuum $T^3$ model in the areal chart, spatial period $2\pi$, with fixed units. The area density of the two symmetry directions is $z>0$. The homogeneous sector is omitted. For each positive integer $k$ there are cosine and sine oscillators. In each, use the scaled plane

$$
 y=\sqrt z\,q,\qquad v=y'/k,\qquad
 y''+(k^2+1/(4z^2))y=0.
$$

The prime denotes differentiation with respect to area. Write the determinant-one evolution matrix from $s$ to $t$ as $M_k=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$. Launch the reference vacuum with covariance $I/2$ in $(\sqrt k\,y,\sqrt k\,v)$ in each oscillator. At the observation slice the two positions are independent normals with variance $P_k/(2k)$, where

$$
 P_k=a^2+b^2,\qquad
 p_k=\Pr[k(y_{c,k}^2+y_{s,k}^2)>1]=\exp(-1/P_k).
$$

The sum of squares is invariant under rotations of the sine and cosine pair, so the test survives the residual circle constraint. Each setting has a fixed dimensionless threshold. Estimating a probability requires repeated preparations at the same endpoints or equivalent statistical access. Even a complete field realization gives only one sample. Equivalence of the Gaussian laws prevents perfect identification from one draw.

The history formulation expresses the probability as
$\|E_{k,t}\Psi_s\|^2$, with $\Psi_s$ the physical history that is vacuum at $s$. The projection is the pullback of the fixed threshold by evaluation at $t$. Its lift commutes with the history constraint. Crucially $E_{k,t}$ **depends on the slice**. Any fixed readout evaluated solely on $\Psi_s$ has an answer independent of the freely chosen $t$. A trigger, a record, or some other specification of the observation event is needed for a fully internal interpretation. Nor can the calibrated scaled variables be silently replaced by the raw $q$ variables. The conversion uses $z$.

## What was known

* Torre derives the wave equation and residual integral condition for this gauge. His original variables have an obstruction to unitary evolution in the representation studied. [Quantum Dynamics of the Polarized Gowdy Model, Sections II and VI](https://arxiv.org/pdf/gr-qc/0206083).
* Corichi, Cortez and Mena Marugán give the scaling, time-dependent mass and unitary dynamics. Their large-mode Bogoliubov coefficient already contains the endpoint terms that produce our leading oscillation. The leading high-frequency information is old. [Scaling and field equation, Eqs. (3.9)–(4.2)](https://arxiv.org/pdf/gr-qc/0603006#page=7), [Eq. (6.12)](https://arxiv.org/pdf/gr-qc/0603006#page=12).
* The Fock uniqueness theorems concern unitary equivalence subject to symmetry and dynamics, with restrictions on the canonical changes. They do not require nature to prepare the calibrated vacuum used here. [Corichi et al.](https://arxiv.org/abs/gr-qc/0607136), [Cortez et al.](https://arxiv.org/abs/gr-qc/0702117).
* The functional description, evolving Gaussian product measures and equivalence of measures are in [Corichi et al., Section IV C, especially Eq. (62)](https://arxiv.org/pdf/0710.0277#page=16). Its complex Fourier coefficients and choice of forward or inverse transport should be converted before comparing signs with a real transfer row.
* Inverse problems using absolute values of Jost functions also occur for compactly supported half-line potentials, with possible bound-state ambiguities. [Aktosun, Sacks and Ünlü](https://arxiv.org/abs/1409.5819). Continuous primordial spectra are used to reconstruct inflationary potentials in [this inverse-scattering study](https://arxiv.org/abs/2606.06900). Our data are at integer harmonics and lengths are unrestricted. The specific inverse-square family makes this possible.
* A different construction infers local geometry from classical correlations with specified probes and rank conditions. [Cui, preprint](https://arxiv.org/abs/2612.25897). Its conclusions about an arrow use additional physical assumptions.

The local gravity study at `4642c45e8534ef6c0f799bedee2c5fdfa71a30d9`, under `pending/time-gauge/gravity`, had already proved recovery of $t$ given $s$ from these powers (`GowdyIdentification`), and of both unequal endpoints from three preparations per harmonic (`GowdyDetector`). It also treated finite observations, the residual physical space, the history quotient and the failure of a single perfect reading. The following argument removes the two shear preparations, treats all integer resonances and finds the exact worst large-mode order. I did not locate this particular inverse theorem in the searches. That is a limited priority assessment.

## Proof of identification

Compare two candidate pairs $(s,t),(u,v)$ with positive coordinates. Suppose $p_k(s,t)-p_k(u,v)=o(k^{-6})$. This includes arbitrary changes to any finite prefix. All limits below concern fixed positive endpoints.

### Step 1. Control the exact wave

Put $h=1/k$, $Q=1+(h/z)^2/4$. Run the terminal data $(y(t),v(t))=(0,1)$ backwards or forwards to $s$. The inverse matrix gives $(y(s),v(s))=(-b,a)$. Since

$$
 (Qy^2+v^2)'=Q'y^2,\qquad
 ((Qy^2+v^2)/Q)'=-Q'v^2/Q^2,
$$

one gets $|y(z)|\le1$ on both sides of $t$, by using the first energy for $z\ge t$ and the second for $z\le t$.

Set $r=h/z$. Use the polynomials $m=A+iB=\sum_{j=0}^6 a_j r^j$,
$p=C+iD=i m-r^2\partial_r m$ with
$a_0=1$ and $a_{j+1}= (j+1/2)^2a_j/(2i(j+1))$.
Here $p$ is a polynomial, distinct from the probabilities $p_k$. Differentiating $e^{i(z-s)/h}(m v-p y)$ leaves a residual of modulus at most
$(405810405/16777216)r^8/h$. Consequently, writing $x=1/s$, $y_*=1/t$ and $\theta=k(t-s)$,

$$
 \begin{pmatrix} A(hx)&C(hx)\\B(hx)&D(hx)\end{pmatrix}\binom{a}{b}
 = R_\theta \binom{A(h y_*)}{B(h y_*)}
 + \binom{e}{f},\qquad
 \max(|e|,|f|)\le\frac{405810405}{16777216}
 \frac{|t-s|h^7}{\min(s,t)^8}.
$$

$R_\theta$ is counterclockwise rotation. The determinant on the left is $1+O(h^8)$. Squaring the norm after inversion gives every coefficient below. This uses finite polynomial identities with a remainder on exact solutions. No formal asymptotic series is assumed to converge.

### Step 2. Use the oscillations

Write $y=1/t$ from here on, and $\delta=t-s$. To second order,

$$
 k^2(P_k-1)=\frac{x^2\cos(2k\delta)-y^2}{8}+o(1).
$$

In particular $P_k\to1$. The function $P\mapsto\exp(-1/P)$ has derivative $e^{-1}$ there. Thus a difference of order $o(k^{-6})$ in the bits' probabilities is equivalent to one of that order in the powers.

There is a common subsequence of positive integers on which both candidate phases return to zero modulo $2\pi$. Take differences of widely separated terms in a converging subsequence on the two circles. Compare the leading limits there, then one and two steps later. This gives equality for the candidates of

$$
 d=x^2-y^2,\quad x^2\sin^2\delta,\quad x^2\sin^2(2\delta).
$$

The sign of $d$ already gives the area ordering. If it vanishes both intervals have zero length. If $\sin\delta\ne0$, the last two entries determine $\cos^2\delta$ by division, then $x^2$, then $y^2$. Positivity fixes both reciprocals. If either interval is resonant, both are.

### Step 3. Resolve the resonances

When $\delta\in\pi\mathbb Z$ the rotation is $\pm I$. For the exact solutions,

$$
 P_k=1+C_2h^2+C_4h^4+C_6h^6+o(h^6)
$$

with

$$
 C_2=d/8,\quad C_4=(-59x^4+10x^3y-5x^2y^2+54y^4)/256,
$$

$$
 C_6=(19275x^6-1956x^5y+594x^4y^2-420x^3y^3+507x^2y^4-18000y^6)/16384.
$$

Both candidates have identical coefficients through order six. At fixed $d\ne0$ set $x=\sqrt{d+y^2}$ and $J=16384(C_6+4d C_4)$. Direct differentiation gives

$$
 \frac{dJ}{dy}=2(x-y)
 (302x^4+27233x^3y+24273x^2y^2+84331xy^3+79861y^4).
$$

The derivative has the fixed nonzero sign of $d$ throughout the positive branch. Equal $J$ forces equal $y$, then equal $x$. On the diagonal $P_k=1$ exactly. This proves the full classification.

## Why order six is sharp for the high-frequency tail

Even if both intervals are known to be forward, there are two with different durations for which the power difference times $k^6$ tends to a finite nonzero limit. The same holds for the bit probabilities. Thus replacing little-$o$ by big-$O$ with an unspecified constant would invalidate the theorem. This statement concerns tail accuracy. It is no lower bound on the number of repetitions needed with a freely chosen finite set of modes.

For $L>0$ and $0<w<1$, write
$x=L(1+w^2)/(2w)$, $y=L(1-w^2)/(2w)$. Then $d=L^2$ and

$$
 \delta=\frac{4w^3}{L(1-w^4)},\qquad
 C_4=-\frac{L^4}{1024 w^2}(5w^6+118w^4+5w^2+108).
$$

Replace $w$ by $rw$, keeping $L$ fixed. To double the duration require
$w^4=W(r)=(2-r^3)/(r^3(2r-1))$. For $1<r\le6/5$ this gives $0<w<rw<1$. The two fourth coefficients agree if

$$
 (5r^2(r^2+1)\sqrt{W(r)}+118r^2) W(r)=108.
$$

The left side is continuous, equals 128 at 1, and is less than 108 at $6/5$. Choose an interior root and set $L=4w^3/(\pi(1-w^4))$. The durations are now $\pi,2\pi$. The strict derivative in Step 3 forces the sixth coefficients to differ.

[Independent Bessel check](verification/gowdy.py) using 95-digit arithmetic, with rounded entries below. Each column of the fundamental matrix is $\sqrt z\,J_0(kz)$ or $\sqrt z\,Y_0(kz)$ and its derivative divided by $k$. This check uses no high-frequency approximation to propagate the data.

| Start | End | $C_2$ | $C_4$ | $C_6$ |
|---:|---:|---:|---:|---:|
| 0.17942954510056 | 3.3210221986903 | 3.871261526 | −220.3666695 | 35063.95578 |
| 0.17962258705495 | 6.4628078942345 | 3.871261526 | −220.3666695 | 34929.49531 |

| $k$ | $k^6$ times power gap | $k^6$ times probability gap |
|---:|---:|---:|
| 1 | 0.022130 | 0.007302 |
| 10 | 21.16556 | 7.57292 |
| 100 | 127.26180 | 46.79898 |
| 1,000 | 134.38312 | 49.43660 |
| 1,000,000 | 134.46047 | 49.46524 |
| Limit | 134.46047 | 49.46524 |

## Proof map

| Claim | Lean source |
|---|---|
| Scaled equation and both energy inequalities | [Ray](ModularTime/GowRay.lean), [Control](ModularTime/GowControl.lean) |
| Polynomial transport and exact error | [Phase](ModularTime/GowPhase.lean), [Wronskian](ModularTime/GowWronskian.lean), [Accuracy](ModularTime/GowAccuracy.lean) |
| Coefficients, rotation, remainder | [Covariance](ModularTime/GowCovariance.lean), [Resonance](ModularTime/GowResonance.lean), [Rotation](ModularTime/GowRotation.lean), [Record](ModularTime/GowRecord.lean), [Limit](ModularTime/GowLimit.lean), [Expansion](ModularTime/GowExpansion.lean) |
| Large harmonics and joint recurrence | [Carrier](ModularTime/GowCarrier.lean), [Returns](ModularTime/GowReturns.lean), [Leading](ModularTime/GowLeading.lean), [Resolved](ModularTime/GowResolved.lean) |
| Strict derivative and endpoint inference | [Invariant](ModularTime/GowInvariant.lean), [Injective](ModularTime/GowInjective.lean), [Endpoints](ModularTime/GowEndpoints.lean) |
| Whole sequence and actual probability transform | [Full](ModularTime/GowFull.lean), [Bit](ModularTime/GowBit.lean) |
| Matching lower example | [Collision](ModularTime/GowCollision.lean), [Hyperbola](ModularTime/GowHyperbola.lean), [Sharp](ModularTime/GowSharp.lean) |
| Application to the gravity branch | [GowdyApplication](verification/GowdyApplication.lean.in) |

For the distinct inverse problem with unknown preparations, see [the cubic occupation threshold](AREA.md). The launch vector used here fails that threshold.

The sample index in Lean is $n=k-1$. The standalone argument quantifies over exact solutions; the application supplies those solutions from the pinned transfer, proves the equality with the history probability, and specializes the sharpness construction. Interpretations of the reduced model and statements about prior art remain outside Lean.

