# When can geometry tell time?

**A gravitational constraint can predict how matter changes with a geometric reading.** In concrete examples it also tells us when different energy levels fail to agree on one time. The equations still need a choice of physical observables, a state or boundary condition and a rule for comparing readings. None of the constructions below shows that making the first measurement starts physical change.

Two results worth separating emerged from this comparison.

* In [the volume model](#does-one-time-work-for-all-energies), a familiar qubit calculation and the local model differ by an inverse-square term after matching variables. A short argument shows which large-volume conclusions survive that difference.
* In [the gravitational reader](#what-if-the-reader-cannot-see-the-radial-direction), hiding the direction of radial motion can change the best advantage over guessing from order $1/R$ to order $1/R^2$. A record of the direction already present in the reader can restore the larger signal. This is a deduction in a specified mixture of two reduced branches. The full gravitational constraint remains an open test.

This is a targeted primary-source review and two written calculations. The linked local formal statements cover their own hypotheses. The new arguments below have no Lean verification or priority claim.

## What a timeless equation buys us

A Wheeler–DeWitt equation $\widehat C\Psi=0$ restricts a joint state of geometry and matter. There is no external time derivative in this equation. There can still be derivatives with respect to the geometry. One way to obtain an effective time is to write a rapidly oscillating gravitational factor times a slower amplitude. In the semiclassical Wentzel–Kramers–Brillouin (WKB) approximation, the gradient of the gravitational phase determines a classical trajectory. A derivative along that trajectory becomes a time derivative in the equation for matter. Changing the sign of the phase reverses the chosen branch.

For a concrete derivation, Chataignier and Krämer obtain the gravitational Hamilton–Jacobi equation, choose the expanding solution and a lapse (the convention for labeling slices), then derive a Schrödinger equation for fluctuations in de Sitter space. Their corrected generator includes a term proportional to the **square** of the matter Hamiltonian. Unitarity through the order calculated relies on a corrected inner product and suitable boundary conditions. This is a perturbative statement. [Eqs. (73)–(80)](https://arxiv.org/pdf/2011.06426#page=11) and [Eqs. (87)–(91)](https://arxiv.org/pdf/2011.06426#page=12).

The distinction matters for a proposed test. A correction proportional to the original Hamiltonian can change a clock's rate. A quadratic correction can change the ratio of two frequencies. Even a tiny instantaneous correction can accumulate without bound. For a homogeneous precedent see [Kiefer, §3.2.1, Eq. (3.16)](https://arxiv.org/pdf/gr-qc/9312015#page=25). Beyond homogeneous models, Chakraborty and colleagues find a universal local phase functional multiplying state-dependent functionals in the asymptotic large-volume, positive-cosmological-constant regime. Their all-orders continuation is explicitly conjectural. The phase drops out of the modulus squared at fixed field configuration. Its dependence on the fields matters for other observables. [§3.3, Eqs. (3.57)–(3.59)](https://arxiv.org/pdf/2303.16315#page=17).

### Can probabilities at two readings establish a history?

Craig and Singh provide a direct warning. In a particular flat Wheeler–DeWitt cosmology with a free massless scalar as clock, a superposition can have a nonzero probability of large volume at each of the two asymptotic clock readings separately. Yet the branch amplitude for **large volume at both ends** vanishes. They calculate the joint alternative with products of projections and check decoherence of the alternative histories. Their bounce probability is zero in this quantization. [Eqs. (4.3)–(4.8)](https://arxiv.org/pdf/1001.4311#page=7). A concrete analogue for a detector is to compare a joint history of one carrier with two separately conditioned snapshots of a port.

There is a different use of decoherence in the cosmology literature. For a superposition of expanding and contracting de Sitter branches, Rotondo and Nambu trace over selected field modes. The branch interference is multiplied by a product of overlaps that decays with scale factor. [Eqs. (31)–(34)](https://arxiv.org/pdf/1805.02346#page=6). Suppression of those terms explains why a specified observer can lose access to interference. It leaves both alternatives in the reduced state.

### Can two different clocks disagree?

| Question | What the cited calculation establishes | Consequence for this project |
| --- | --- | --- |
| Can descriptions of one constrained quantum theory be equivalent? | For a noninteracting clock quadratic in its momentum, a covariant clock measurement, relational observables and reduced descriptions agree sector by sector in frequency. [Höhn, Smith and Lock, Eq. (10)](https://arxiv.org/pdf/2007.00580#page=6) and [§V, Theorems 1–4](https://arxiv.org/pdf/2007.00580#page=14). | Carry the observables and the allowed state space through the change. A volume-dependent potential or a clock–matter interaction needs its own argument. |
| Can choosing a clock change the quantum theory? | In a flat cosmology with scalar matter and a fluid, enforcing unitary evolution in different clocks imposes different boundary conditions. Fluid time yields a bounce, scalar time can yield recollapse, and the volume clock follows singular trajectories for the semiclassical examples. [Gielen and Menéndez-Pidal, §3.4](https://arxiv.org/pdf/2109.02660#page=23) and [§§4.1–4.2](https://arxiv.org/pdf/2109.02660#page=34). | Compare the domains and boundary fluxes before attributing disagreements to different readings of the same physical state. |
| Can one keep evolving past a maximum size? | In a recollapsing model Martínez, Bojowald and Wendel use a monotone parameter and reverse the sign in the branch equation at a momentum-dependent turning point. [Eqs. (16)–(20)](https://arxiv.org/pdf/2309.07825#page=5). | The same size can label two events. The continuation rule uses more information than size alone. |

The [local frame study](../../processed/time-gauge/README.md) concerns a different ambiguity. A reading-dependent change of basis can make a conditional vector constant when all such transformations are allowed. Preserving a specified division into parts imposes additional invariants, including the Schmidt spectrum of a pure bipartite state. Preserving the full finite, connected, noninteracting constraint imposes stronger restrictions still. In a gravitational application the key question is which transformations preserve the *same detector*, including its location, couplings and accessible degrees of freedom. [Local entanglement argument](../../processed/time-gauge/parts/README.md) and [constraint rigidity](../../processed/time-gauge/rigidity/README.md).

## Does one time work for all energies?

The [local size experiment](../frontiers/SIZE_TIME.md) takes $s=\sqrt{\text{spatial volume}}\ge1$, $k>0$, $q>-1$ and three rest energies $E=0,e,2e$ with $e>0$. Each component solves

$$
y_E''+(k^2s^{2q}+E)y_E=0.
$$

Take only the growing branch with all three leading coefficients nonzero. Can a single complex rescaling make the three amplitudes approach $c_E e^{-iET(s)}$, with constant coefficients? Any real function $T$ is allowed. One relative phase could always be matched by choosing a time. The third level imposes an independent check.

Let $r_E=\sqrt{k^2s^{2q}+E}$ and $\phi_E=\int_1^s r_E(x)\,dx$. The growing amplitudes have leading form $u_E e^{-i\phi_E}/\sqrt{r_E}$. The combination $D=\phi_0+\phi_{2e}-2\phi_e$ removes every putative common time. For $q>0$,

$$
D'(s) \sim -\frac{e^2}{4k^3s^{3q}}.
$$

The integral converges precisely above $q=1/3$. The exact square-root inequality in [Never.lean](../../processed/time-gauge/many/Never.lean) also handles nonpositive powers. The consequences depend on what counts as success.

* **Keep every level.** An asymptotic fit exists exactly for $q>1/3$. The proposed $d\tau/ds=1/(2ks^q)$ gives unlimited duration only for $q\le1$. The coincidence with the acceleration threshold uses the specific scale factor $s^{2/3}$ in this model. [Whole.lean](../../processed/time-gauge/many/Whole.lean) and [Clock.lean](../../processed/time-gauge/many/Clock.lean).
* **Keep any nonzero limit.** For $q<0$, the common normalization that retains the lowest level suppresses the others. A constant state passes. Failure now occurs exactly for $0\le q\le1/3$. [Regimes.lean](../frontiers/time-gauge/Regimes.lean).
* **Test it.** On two identical coherent copies, mix $|0,2\rangle$ with $|1,1\rangle$. Their total rest energies agree. The difference of the two output probabilities is $2\operatorname{Re}(y_0y_{2e}\overline{y_e^2})/(\sum_E |y_E|^2)^2$. It must converge for a successful fit. In the failure interval it approaches both signs of a nonzero contrast along different sequences of sizes. A fixed one-copy, energy-conserving effect sees only populations. This is an asymptotic criterion, with no universal finite observation window or supplied access to two copies. [One-copy obstruction](../frontiers/time-gauge/Population.lean), [two-copy theorem](../frontiers/time-gauge/SingleModel.lean) and [experimental assumptions](../frontiers/SIZE_TIME.md).

### A direct check against the qubit cosmology

Nambu's flat cosmology has spatial volume $\rho$, positive $\lambda$ and qubit energies $\varepsilon=\pm\omega/2$ in the rescaled equation. The regular solution includes both signs of the large-volume phase. His clock dynamics also explicitly assumes the qubit Schrödinger law when parameterizing the clock state. [Eqs. (6)–(11)](https://arxiv.org/pdf/2201.02770#page=3) and [Eqs. (13)–(17)](https://arxiv.org/pdf/2201.02770#page=4). Rotondo and Nambu instead condition geometry on a specified matter clock and explain when off-diagonal terms in a geometric connection can be neglected. Their classical identification uses a semiclassical branch and a choice of lapse. [Eqs. (51)–(53)](https://arxiv.org/pdf/1901.02767#page=7).

**Matching the variables.** In Nambu's Eq. (10) substitute $\rho=s^2$ and $\Psi_\varepsilon(\rho)=s^{1/2}y_\varepsilon(s)$. Since $4\rho\partial_\rho^2=\partial_s^2-s^{-1}\partial_s$, this gives

$$
y_\varepsilon''+
\left(4\lambda s^2+4\varepsilon-\frac{3}{4s^2}\right)y_\varepsilon=0.
$$

The [earlier local comparison](../../processed/time-gauge/many/README.md#prior-work) correctly locates the leading $q=1$ behavior. Exact identification would miss the inverse-square term, the shifted energy convention and the state chosen at the origin. Integrating the frequency gives $\sqrt\lambda\,\rho+\varepsilon\log\rho/(2\sqrt\lambda)+O(1)$, consistent with the two signs in Eq. (13). The two-level calculation cannot decide the three-level question.

**How much of the threshold survives?** Add a real scalar potential $V_E(s)$ to each channel, continuous on a tail, with $\int^\infty |V_E|/r_E\,ds<\infty$. This includes $b_E/s^2$ for all $q>-1$ and the three nonnegative energies above. For Nambu's negative energy take the tail on which the unperturbed frequency is positive. Set $t=\int r_E ds$, $g=r_E^{-1/2}$ and $y=gz(t)$. Direct differentiation gives

$$
z_{tt}+z=-\frac{V_E+g''/g}{r_E^2}z.
$$

Here $g''/g=O(s^{-2})$, so the right-hand coefficient has integrable magnitude in $t$. Rotate the vector $(z,z_t)$ back by the free oscillator evolution. Its new first-order coefficient matrix has integrable norm. The integral equation bounds the fundamental matrix and its inverse by the exponential of that integral. Integrating over a tail then makes both Cauchy, so the limiting map is invertible. The two branch coefficients can therefore still be prescribed on the tail, with the same leading frequencies and envelopes. This preserves the criterion **for solutions selected by their large-size branch coefficients**. A boundary condition at small volume can mix the branches or forbid those solutions. A change of the physical inner product could also change the operational probabilities. This argument establishes neither such a boundary condition nor an identification of detector algebras.

## Which gravitational clock and whose detector?

Several incompatible operations are called reading a clock in Jackiw–Teitelboim (JT) gravity, a two-dimensional theory in which a scalar gravitational field called the dilaton plays the role of area. The following comparisons hold different things fixed.

| Reading | Physical input and output |
| --- | --- |
| Boundary radar | The emission and return times of a light signal locate a bulk point. Matter correlations refer to this particular frame. [Blommaert, Mertens and Verschelde, Eqs. (1.8)–(1.9)](https://arxiv.org/pdf/1902.11194#page=8). |
| Extrinsic curvature of a slice, or York time | Different slices of **one** diamond are compared. For conformal matter the geometric flow permits a constraint $K_{\rm grav}+K_{\rm matter}=0$ and a dressed matter observable $a(s+S)$ referring it to the gravitational clock. [Blommaert and Chen, Fig. 7](https://arxiv.org/pdf/2602.22153#page=27) and [Eqs. (4.3)–(4.9)](https://arxiv.org/pdf/2602.22153#page=35). |
| Affine extent of a null ray | A tip and corners define a reading that varies with the **width of the diamond**. At fixed corner charges the model admits mutually orthogonal states with the same clock probabilities and identical matter factor. [Chandrasekaran v5, Eqs. (2.4)–(2.7)](https://arxiv.org/pdf/2611.34924v5#page=7) and [Eqs. (2.13)–(2.14)](https://arxiv.org/pdf/2611.34924v5#page=10). |
| Unimodular time | Promoting vacuum energy to a dynamical variable introduces a conjugate spacetime volume. The Euclidean disk calculation relates it to a boundary phase. This volume differs from the spatial volume of a single cosmological slice. [Etkin and Rassouli, §4.1, Eqs. (4.9)–(4.20)](https://arxiv.org/pdf/2601.07911#page=27). |

There is an explicit gravitational precedent for reducing to a clock perspective. Freidel and Kirklin give a map $R$ from the physical space to the radiative space, with $R^\dagger R$ the physical projection and $RR^\dagger=I$. They transform the observable algebra too. Their separate null-ray construction distinguishes faithful operator dressing from perfectly distinguishable clock states. [§§7.1–7.2, Eqs. (7.20)–(7.26)](https://arxiv.org/pdf/2604.02228#page=47). An isomorphism between descriptions supplies no physical operation that fills a memory.

### Checking the null-cone source against the local proposal

The version checked here is [v5, 14 December 2026](https://arxiv.org/abs/2611.34924v5). Section 2 still uses $v=2\lambda/w$, the fraction of proper distance, to label matter. With the regulator removed, Eq. (2.4) implies that the affine fraction at that cut is

$$
\frac{u}{u_*}=\frac{\sinh(vw/2L)}{\sinh(w/2L)}.
$$

Here $w$ is the width and $L$ the curvature radius. A proper-distance midpoint samples affine fraction $1/[2\cosh(w/4L)]$. As the diamond grows, the detector can sample different material even when the matter profile is fixed in affine fractions. The [local cut calculation](../../processed/time-gauge/cut/README.md) survives this source check. Its [field calculation](../../processed/time-gauge/field/README.md) adds reflecting walls and a strip vacuum. The source leaves Gaussian centers and widths free and includes a shared constant mode. [Eqs. (2.11)–(2.12)](https://arxiv.org/pdf/2611.34924v5#page=9). Mutual information counts both classical and quantum correlation. The local logarithmic negativity values are numerical estimates for that state and partition.

The [local corner review](../../processed/jt-clock-review/README.md) additionally identifies the momentum conjugate to $\log(u_*/L)$ with minus the dilaton gain, under a particular corner convention and fixed affine profiles. Keeping the source's proper fractions gives a stress-dependent correction in the review's calculation. The source's homogeneous variation in [Eq. (2.9d)](https://arxiv.org/pdf/2611.34924v5#page=9) alone cannot fix a term unchanged by that variation. A sharp gain, unitary implementation of the field relabeling and admissible boundary conditions for the conjugate generator are separate physical assumptions.

**An operational comparison.** Fix one material detector by its worldline, support and coupling. Transform that detector with the state when switching coordinates. If the two descriptions are unitarily equivalent on their stated domains, their predicted probabilities agree by conjugation. Keeping the *numerical* midpoint fixed in both conventions tests two detectors. A failure of the first comparison, after matching the regulator and the field representation, would locate a real problem with the claimed equivalence. The [continuum analysis](../../processed/jt-autonomy/continuum/README.md) already gives a reason to check endpoint behavior.

### What can a material memory actually report?

* With gain fixed exactly, projecting an absolute clock bin generally leaves the sector. In a separate relative-marker example, a stipulated exchange gives 80% versus 50% yes probabilities, hence 65% correct guesses at equal prior odds. A hidden random sign can give the same dephased state. [Observer study](../../processed/jt-observer/README.md).
* In the fixed diamond with one free scalar, the designated bit followed along its characteristic stays at chance for that comparison. A port can score 65% because the *signal itself* arrives there. The [free-field calculation](../../processed/jt-autonomy/README.md) distinguishes transit from writing the old bit.
* A [material ring or a dynamical boundary](../../processed/jt-memory/README.md) adds physical interactions. [Designed contacts](../../processed/jt-classical/README.md) can preserve a display population. A [calibrated parity recorder](../../processed/jt-capacity/gravity/Record.md) transfers an existing joint correlation for either radial sign. An [independent-reader problem](../../processed/jt-capacity/gravity/Spectrum.md) instead starts with the same reader state for two marker values. Its single-branch optimum depends on the old spectrum and a gravitational phase budget. These are distinct statistical experiments.

The geometry of the ring has precedents in the circular vacuum reduction of [Achúcarro and Ortiz, Eqs. (6)–(9)](https://arxiv.org/pdf/hep-th/9304068#page=4) and the shell junction conditions of [Mann, Oh and Park, Eqs. (2.11)–(2.17)](https://arxiv.org/pdf/0812.2297#page=6). The subsequent [choice of canonical momentum and quantization after selecting a radial branch](../../processed/jt-capacity/gravity/README.md) is additional local modeling. The following calculation is conditional on it.

## What if the reader cannot see the radial direction?

The [open question in the local review](../frontiers/CLOCK_PRIORITY.md) is whether the record survives both branches and inaccessible gravity. A tractable first case is an inaccessible **classical sign** of radial momentum. Equivalently, it could be an orthogonal branch label traced out after branch-preserving controlled unitaries, with no other gravitational record. This leaves out scattering between branches and any record of the reader's energy in the geometry.

**Result in this model.** At large source radius $R$, a reader with no clue about the sign can learn a new bit with optimal excess success of order $R^{-2}$. If its best prior guess of sign succeeds with probability $(1+w)/2$, the best excess success over devices and preparations at this $w$ is

$$
\boxed{\displaystyle
 \sup(P_{\rm marker}-1/2)=\Theta\!\left(\frac{w}{R}+\frac{1}{R^2}\right).}
$$

Here $w\in[0,1]$ denotes sign information, unrelated to the width above. The constants hold for fixed geometry and coupling scale. This is a statement about the optimal **scaling**. An individual reader can do worse, including exactly chance. The elementary cancellation of first-order evolution under a symmetric Hamiltonian ensemble is familiar. [Kropf, Gneiting and Buchleitner, §III, Eqs. (7)–(10)](https://arxiv.org/pdf/1511.08764#page=3). The comparison here concerns a uniform bound with radial ordering, prior sign information and an achievable rate under a particular pressure restriction.

### Upper bound for arbitrary finite readers

Let $x$ be one of two equally likely conserved marker costs. Independently of $x$, sign $\sigma=\pm1$ has probability $\pi_\sigma$ and the whole old reader has conditional density $\rho_\sigma$. Include every accessible auxiliary label in that density. The sign itself is unavailable. Write

$$
\rho=\pi_+\rho_++\pi_-\rho_-,
\qquad D=\pi_+\rho_+-\pi_-\rho_-,
\qquad w=\|D\|_1 .
$$

The trace norm is the sum of singular values. Projecting onto the positive part of $D$ gives the optimal sign guess, including the prior bias. For equally likely markers the excess success is a quarter of the output trace-norm difference. [Binary discrimination derivation, p. 2](https://arxiv.org/pdf/quant-ph/0610027#page=2).

Use the same material cost operator $M(r)$ on both branches and the same final measurement. As a relation between radii the reader obeys

$$
\rho'_{x,\sigma}(r)=\sigma\,\mathcal L_x(r)\rho_{x,\sigma}(r),
\qquad \mathcal L_x(r)Z=-i[H_x(r),Z],
\qquad H_x(r)=p_r(xI+M(r))/\epsilon .
$$

The initial condition at $R$ is $\rho_\sigma$. There is no separately supplied drive. Let $a>c\ge0$ be the two vacuum horizon radii, $\Delta=a^2-c^2$, $\epsilon=4G_3\hbar>0$, $R>a$. On the ordinary exterior the [local momentum bound](../../processed/jt-capacity/gravity/README.md) gives

$$
0\le p_r(j)\le X(r)=\tfrac12\log\frac{r^2-c^2}{r^2-a^2},
\qquad A=\int_R^\infty\frac{X(r)}{\epsilon}\,dr
=\frac{\Delta}{2\epsilon R}+O(R^{-3}).
$$

Subtract the midpoint of the spectrum of $H_x$ inside the commutator. Then $\|\mathcal L_x(r)Z\|_1\le X(r)\|Z\|_1/\epsilon$. Integrate the evolution twice, keeping the exact normalized density in the last integral. For any final section $T\ge R$, sign averaging gives

$$
\bar\rho_x(T)=\rho+\int_R^T\mathcal L_x(r)D\,dr+E_x,
\qquad \|E_x\|_1\le
\int_R^T\!dr\int_R^r\!du\,\frac{X(r)X(u)}{\epsilon^2}
\le A^2/2 .
$$

The two sign factors in the remainder multiply to one. No commutation between radii is needed. Subtract the two marker predictions, take the norm, and divide by four to obtain

$$
\boxed{P_{\rm marker}-1/2\le wA/2+A^2/4.}
$$

If the signs are equally likely and the old reader is identical on both, $D=0$. The same quadratic upper bound applies to the **worst** of two fixed but unknown signs with one common device and old state, because the worse score cannot exceed the average.

### A single qubit attains both powers

Use equal sign weights. Write $X,Y,Z$ for Pauli matrices and fix $0<\gamma<1$. Take

$$
\rho_\sigma=\tfrac12\{I+[\gamma(1-w)+\sigma w]X\}.
$$

These are valid states for every $w$ and give exactly $\|D\|_1=w$. For $w=1$ the marginal reader is completely mixed, yet its correlation with sign is perfect. For $w=0$ it has some polarization but no sign information.

Use the [existing pressure-compatible contact](../../processed/jt-capacity/gravity/Record.md) with axes relabeled. Set $h=d=\Delta/8$, $x\in\{0,d\}$. Let $S(t)$ be zero below zero, $3t^2-2t^3$ on $[0,1]$, and one above one. In the $Z$ basis use upper cost $h$ and lower cost $m(r/R)=h[1+S(r/(2R)-1)]/2$ up to $4R$. The magnitude of the rotation angle is

$$
\theta_x(R)=\frac1\epsilon\int_R^{4R}
[p_r(x+h)-p_r(x+m(r/R))]\,dr.
$$

Each sign rotates by $\sigma\theta_x$ about $Z$. After averaging, the Bloch vector is

$$
b_x=\big(\gamma(1-w)\cos\theta_x,\ w\sin\theta_x,\ 0\big).
$$

The optimal fixed measurement has axis parallel to $b_d-b_0$ and excess success $|b_d-b_0|/4$. It can be a conserved display. For the corresponding Pauli observable $Q$, beyond $4R$ use $M(r)=hI+h(I-Q)S(r/(4R)-1)/2$. Its generator commutes with $Q$. All costs satisfy $0<j\le3\Delta/8<\Delta/2$ and $0\le rj'\le2j$ by $(1+t)S'(t)\le2(1+S(t))$ on the ramp. The axis is fixed in the design before comparing the two hypotheses.

The [large-radius momentum limit](../../processed/jt-capacity/gravity/Spectrum.md) is $r^2p_r(j)\to F(j)=(\Delta-\sqrt{\Delta^2-4j^2})/2$. With $z=r/R$ the momentum difference after rescaling is bounded by $R^2X(Rz)=O(z^{-2})$ for sufficiently large $R$. Hence

$$
R\theta_x\to C_x=\frac1\epsilon\int_1^4
\frac{F(x+h)-F(x+m(z))}{z^2}\,dz,
\qquad C_d>C_0>0 .
$$

The strict inequality follows from strict convexity of $F$ and a nonzero cost gap on $[1,2]$. Thus $\sin\theta_d-\sin\theta_0$ is asymptotic to $(C_d-C_0)/R$, while $\cos\theta_0-\cos\theta_d$ is asymptotic to $(C_d^2-C_0^2)/(2R^2)$. These contributions lie on perpendicular axes. For $w\le1/2$ the cosine term retains at least half its coefficient. For $w>1/2$ the sine term dominates. This proves the stated rate uniformly in $w$. At $w=0$ the $X$ test gives the same probabilities on each sign separately, proving the matching worst-sign rate as well.

**Numerical check.** Set $a=2$, $c=1$, $\epsilon=0.1$, $\gamma=0.7$. Integrate over $z=r/R$ with composite Simpson quadrature on $[1,2]$ and $[2,4]$, 1,024 panels each. Doubling the panels changed both angles by less than $10^{-12}$ at the tabulated radii. For reproduction the scalar momentum used was

$$
p_r(j)=\log\left(1+\frac{j}{r(n+v)}\right),
\quad n=\tfrac12(\Delta r/j-j/r),
\quad v=\sqrt{\left(\frac{\Delta^2}{4j^2}-1\right)r^2+\frac{a^2+c^2}{2}+\frac{j^2}{4r^2}} .
$$

With $B=P_{\rm marker}-1/2$ for this qubit, $C_0\approx0.24002040$ and $C_d\approx0.60769454$ give the predicted last row.

| $R$ | $R^2 B$ at $w=0$ | $R B$ at $w=1/4$ |
| ---: | ---: | ---: |
| 16 | 0.02723204 | 0.02298601 |
| 64 | 0.02726973 | 0.02298004 |
| 256 | 0.02727209 | 0.02297966 |
| Limit | 0.02727225 | 0.02297963 |

The table scales the excess above chance by the indicated power of radius. The calculation checks one construction. The bound for arbitrary devices comes from the norm argument.

### What tracing out gravity could change

There is a sharper target than asking whether *some* coherence survives. Suppose that at the lock, the two cost levels leave normalized, inaccessible gravitational states $g_{x,\mathrm{high},\sigma}$ and $g_{x,\mathrm{low},\sigma}$ without changing their material populations. In the same material basis define $k_{x,\sigma}=\langle g_{x,\mathrm{high},\sigma}|g_{x,\mathrm{low},\sigma}\rangle$. Tracing them out changes the transverse Bloch coordinate to

$$
\tilde c_x=\frac12\sum_{\sigma=\pm1}
[\gamma(1-w)+\sigma w]e^{i\sigma\theta_x}k_{x,\sigma}.
$$

The best excess success on the qubit is $|\tilde c_d-\tilde c_0|/4$. A common overlap $k$ multiplies the previous bias by $|k|$. Perfectly distinguishable gravitational records of the levels erase this signal. If $|k_{x,\sigma}-k|\le\eta$ uniformly, each transverse coordinate moves by at most $\eta$ from its common-overlap value. The bias changes by at most $\eta/2$. Thus a nonvanishing common overlap with deviations $o(R^{-2})$ suffices to retain the blind-reader scaling for this construction. A marker-dependent overlap could itself introduce the dominant signal.

**Decisive check.** Quantize before solving for the radial momentum. Specify the physical inner product, two normalizable branch packets and the same material effect at the source and lock. First check that this description even permits a common material subsystem and the partial trace just used. If it does, calculate the four overlaps and any branch transitions. If it does not, compare expectations of the dressed material effects directly. For $w=0$, a verified order-$1/R$ signal would falsify at least one assumption of the sign-only model. A detector that already measures the sign, or a separate orientation-dependent coupling, changes the comparison. The result concerns discrimination of an independent marker. The previously calibrated [65% parity transfer](../../processed/jt-capacity/gravity/Record.md) uses a pre-existing correlation and a finite phase budget large enough to realize two chosen rotations.

## Can entanglement supply causal order?

Three different bodies of evidence bear on this question.

**Spatial connectivity.** Van Raamsdonk relates decreasing entanglement to decreasing separating area and increasing distance in examples with a holographic description. The inference uses the area prescription and a relation between massive-field correlators and geodesic distance. [pp. 3–6](https://arxiv.org/pdf/1005.3035#page=4). A distance is symmetric under exchange of its endpoints. The [local black-hole exchange model](../../processed/black-hole-time/README.md) makes the directional ambiguity concrete. Its overlap table identifies opposite pairs on a square. Reflection can fix the present symbol while swapping both possible successors. [Stationary cut balance](../../processed/black-hole-time/flow/Balance.md) also kills net current across any complete cut of that closed finite model. This example does not model Hawking emission.

**A sharp causal threshold.** Leutheusser and Liu ask whether a left perturbation becomes detectable to a right observer only beyond a threshold. They construct a flow using a state and **nested observable algebras** with a one-sided modular inclusion. Their holographic argument invokes a large-$N$ limit. [§II, Eqs. (2.4)–(2.8)](https://arxiv.org/pdf/2110.05497#page=6) and [§III, Eqs. (3.1)–(3.5)](https://arxiv.org/pdf/2110.05497#page=11). In finite dimension with one fixed generator and effect, the difference of two probabilities is a finite sum of exponentials. If it vanishes on an open interval it vanishes identically. A finite apparatus can approximate a threshold or cross a detection tolerance. An exact onset needs a different assumption. Likewise, the [local reconstruction of a light cone](../../processed/time-gauge/spacetime/README.md) starts from a nonempty relation of later, irreducibility and maximal symmetry. It constrains the shape of that relation while leaving its orientation open.

**Operational direction.** Cotler and colleagues probe influence by changing a unitary in one region and examining another. [§2.3, Eqs. (11)–(13)](https://arxiv.org/pdf/1811.05485#page=14). Ferradini, Mazzola and Vilasini relate an operational version to signalling under time-reversible interventions. Their maps can give differently directed graphs with the same signalling relations for that restricted operation set. [Theorem 8](https://arxiv.org/pdf/2603.12283#page=29) and [Corollary 9 and Remark 7](https://arxiv.org/pdf/2603.12283#page=31). The [local three-lab model](../../processed/clock-emergence/Joint-test.md) obtains a unique ordering from responses across stationary preparations. The [reverse-control calculation](../../processed/clock-record-time/Controls.md) shows why physical access to the reverse intervention deserves an explicit check.

A stronger comparison is available if the apparatus can collect **complex interference data**. Lie uses coherent alternatives applying local unitaries at two events, with readout in their common future. For the reconstructed operator, density-operator marginals and positivity of one block matrix containing its reshuffled entries characterize compatibility with $A\to B$, even allowing an initially correlated environment. [Definition 1 and Eq. (1)](https://arxiv.org/pdf/2612.13442#page=2) and [Theorem 1, Eq. (3)](https://arxiv.org/pdf/2612.13442#page=3). Apply the criterion separately to each orientation using the prescribed event conventions. An ordinary dial–lamp probability table lacks these phases. The useful test is to derive the interferometer from the allowed couplings, then check whether its full data exclude either orientation. Supplying a common future for recombination already supplies some causal structure.

## What would move the emergence claim forward?

1. **Keep the same physical clock through a change of description.** Match the full state, boundary conditions, inner product and detector effects. A discrepancy after that match would challenge equivalence. Holding coordinate labels alone fixed can manufacture a change of apparatus.
2. **Account for information about direction.** Compare the two radial signs with identical old readers, then with calibrated sign correlations. Measure the excess probability across radii. Distinguish a direction supplied in the initial data from one inferred after the contact.
3. **Separate a reading from its production.** Give two explicit physical laws for the same preparations and allowed interactions, one permitting the proposed onset and one using stationary correlations. Specify one accessible probability that differs even after including failed trials and hidden memory. Until such a difference is derived, conditional dynamics, a durable display and an inferred order can coexist without resolving whether a measurement initiates time.
