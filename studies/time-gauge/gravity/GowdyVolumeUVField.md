# Reading log area from a finite record of the original field

Fix the circle, marking and normalization of the [polarized reduction](GowdyVolumeUVSum.md). The field has one fluctuating gravitational polarization. This result uses its nonconstant modes in the sector with equal counterpropagating occupation numbers at each frequency. There is no bound on total excitation or on signed scale momentum. A measurement consists of one binary outcome for each of the first $N$ frequencies at **one** area slice.

For every fixed normalized vector, the error probability for any positive tolerance tends to zero. A common finite $N$ works to any specified accuracy and confidence on a compact family of inputs and a compact range of log areas, including along a fixed continuous history. In contrast, with completely unknown preparation and fixed $N$, every outcome law at one area is also an outcome law at any other area.

## What is measured

Let $q_c,q_s$ be the real orthonormal Fourier coefficients of the polarization at frequency $\nu=n+1$. The [moving coordinate](GowdyVolumeMoving.md) only shifts the constant mode. The test uses the same function of the original field at every slice,
$$
 U_n=\exp\!\left(i\nu(q_c^2+q_s^2)\right).
$$
This expression is invariant under a change of circle origin. At log area $b$, the [canonical scaling](GowdyVolumeUVScale.lean) gives $D=Q_c^2+Q_s^2=\nu e^b(q_c^2+q_s^2)$. Consequently the representation of this test in the fixed scaled Hilbert space is $U_n(b)=\mathrm{push}(2e^{-b})$ at site $n$. [`field_eq` and `gate_eq`](GowdyVolumeUVFieldBase.lean) check the two descriptions. A device with access only to scaled $Q$ would need the conversion factor.

[`positionKet_embed`](GowdyVolumeUVPushFieldBase.lean) identifies the number-basis columns with the original two-oscillator $D$. [`position_unique`](GowdyVolumeUVPushField.lean) shows that the unitary family starting at the identity with the right derivatives $U(g)iD/2$ on those columns is unique. Its vacuum characteristic function for $D$ agrees with that of a mean-one exponential. This justifies the exponential notation without choosing a maximal differential-operator domain for a position representation.

## A single calibration

For result $e_n=\pm1$ apply the branch $(1+e_nU_n)/2$. The [joint instrument](GowdyBinaryBase.lean) assigns to each string the squared norm of the product of those branches acting on the input $X$. They commute, and the probabilities sum to one. The proof allows correlated outcomes.

Write $R_N=\sum_{n<N} e_n/N$. The calibration uses no unknown state or true reading,
$$
 \widehat b_N=\tfrac12\log\frac{R_N}{1-R_N}\quad (0<R_N<1).
$$
Count every invalid value as a failure. The [reference response](GowdyVolumeUVFieldBase.lean) is
$$
 c_b=\frac1{1-i e^{-b}},\qquad F(b)=\operatorname{Re}c_b=\frac1{1+e^{-2b}} .
$$
The [mean of the local unitaries](GowdyProductMean.lean), $A_N=N^{-1}\sum U_n$, converges strongly to $c_b I$ in this representation. On an initial vector whose modes from $M$ onward are vacuum, the centered contributions from those later sites are mutually orthogonal and orthogonal to the initial block. The uniform contraction bound extends convergence by density. The [varying-gate argument](GowdyVolumeUVFieldVary.lean) also works across scale-momentum superpositions.

For $N>0$ and tolerance $\varepsilon>0$ set
$$
 d=\min\{F(b)-F(b-\varepsilon),F(b+\varepsilon)-F(b)\}>0.
$$
[`variance_complex`](GowdyBinaryComplex.lean), [`accuracy`](GowdyVolumeUVFieldEstimate.lean) and [`risk_bound`](GowdyVolumeUVFieldRisk.lean) give
$$
 \Pr(\text{invalid or }|\widehat b_N-b|\ge\varepsilon)
 \le \frac{\|(A_N-c_b I)X\|^2+1/N}{d^2}.
$$
If the sites from $M$ onward are in vacuum almost everywhere and $N\ge M$, the numerator is at most $2/N+4M^2/N^2$. This bound allows arbitrary entanglement within the first $M$ modes and with scale momentum. Saturation of $F$ at the ends of the real line limits the practical range.

## What the quantifiers buy

[`uniform_history`](GowdyVolumeUVFieldHistory.lean) proves a common bound for all readings in a compact interval along continuous unitary histories of compact sets of initial states. [`uniform_propagation`](GowdyVolumeUVFieldPropagation.lean) extends it to every propagation with the specified local oscillator action and composition, including choices of endpoint phases without regularity in $b$. All string probabilities agree. The [momentum shear](GowdyVolumeUVFieldComm.lean) also preserves the probabilities.

For any two readings $a,b$, apply the [squeeze](GowdyVolumeUVFieldSqueeze.lean) of parameter $(b-a)/2$ at the first $N$ sites. The resulting state at $b$ [matches the entire record distribution](GowdyVolumeUVFieldMimic.lean) of the original state at $a$. For separation at least $2\varepsilon$ the [error probability](GowdyVolumeUVFieldWorst.lean) of this sequence can tend to one. These normalized preparations change with $N$. For $a\ne b$ they [converge weakly to zero](GowdyVolumeUVFieldSeparate.lean). No nonzero bounded map intertwines all corresponding gates. This last statement compares representations of the **same unscaled gate family**. It leaves the unitary evolution of the scaled state intact.

## Interpretation and literature

Torre proved mutual singularity at different times for Gaussian configuration measures of a polarized Gowdy field in [`5 of his Schrödinger representation paper](https://arxiv.org/pdf/gr-qc/0607084#page=12) [[1]](https://consensus.app/papers/torre-schrödinger-representation-for-the-polarized-gowdy/w:41e0299e-4cb5-4799-8e65-1e5554af2940/?utm_source=chatgpt). Corichi, Cortez, Mena Marugán and Velhinho explain the different behavior of the rescaled variable with [unitarily implementable dynamics](https://arxiv.org/pdf/0710.0277#page=20) [[2]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-schrödinger-representation/w:15eced62-fc9b-45cb-b4b5-02bc757bf6a3/?utm_source=chatgpt). The present construction tests bounded functions by finite binary instruments in the signed model. It does not identify our states with either paper's Gaussian measures or claim priority for singularity.

The [coherence diagnostic](GowdyVolumeUVCoh.md) uses fixed operators in the scaled representation and needs regular data. Here the test is fixed in the original field and its representation changes with area. Its success even for arbitrary continuous dynamics shows that the limiting calibration is kinematical. It does not derive the gravitational Hamiltonian. We assume access to global Fourier components with frequency-dependent coupling, ideal binary measurements and an assigned slice. Energy cost, an autonomous trigger and the disturbance of later readings are separate questions.
