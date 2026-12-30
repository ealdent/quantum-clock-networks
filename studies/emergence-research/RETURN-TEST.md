# One extra yes or no question recovers the complex history

There is a way to replace the ground assumption in [RECORDS](RECORDS.md) by a new measurement resource. At the end of the experiment ask whether the system is **back on its prepared ray**. The operator for yes must be the calibrated rank-one projection $G=|g\rangle\langle g|$. This is a substantial assumption. A stationary preparation need not come with a test for that exact ray. A degenerate energy test does not implement it.

## 1. What to record

Use the binary projections of [RECORDS](RECORDS.md#1-what-the-observer-gets), a unit vector $g$ and a stationary translation model. The prepared energy is set to zero. There is no sign, simplicity or gap condition on the generator. Let $x=(x_1,\ldots,x_n)$ be the chronological list of settings, let $W_x=P_{x_n}\cdots P_{x_1}$, and put
$$
     z(x)=\langle g,W_x g\rangle,\qquad z(\varnothing)=1,\qquad
     p=z(x_1)=\|P_{x_1}g\|^2 .
$$
At each ordered list of lengths one through $m$, retain just two **joint** probabilities.

| Answers before the return test | Last answer to $G$ | Probability |
|---|---|---|
| All yes | Yes | $A(x)=|z(x)|^2$ |
| First no, all others yes | Yes | $B(x)=|z(x)-z(x_2,\ldots,x_n)|^2$ |

The second identity uses $I-P_{x_1}$ and linearity. No control qubit, coherent superposition of orders or complex readout is used. The experiment does require a fresh copy of the prepared state per trial, arbitrary ordered settings including reversals, and a projective update within each answer.

**Theorem.** Suppose one proposed stationary model has real analytic complex functions $z$ of the real settings through length $m$. This holds in particular for a finite-dimensional reachable system or a bounded generator there. Then these two real tables determine **all complex ordered amplitudes through exactly the same depth**, up to one common conjugation. Conversely they depend only on those amplitudes modulo that choice. The competing stationary model may have any dimension, unbounded energies and no analyticity assumption. At aligned labels it is enough that the competing projections vary strongly continuously. They need not even form an orbit for this part.

The depth counts the questions preceding $G$. We mean exact tables on the available line of settings, including periods, not one observation per list. At $p=0$ or $1$ the result is trivial from $A(x_1)=p^2$. Otherwise $0<p<1$. All complex signed-outcome amplitudes follow by expanding complements. Ordinary joint probabilities for $n$ questions involve products $W^* W$ of length up to $2n-1$ after idempotence. Thus a *truncated* amplitude theorem alone should not be read as an ordinary probability theorem at the same length.

**Recovering dates.** If $m\ge2$, the setting values can even be erased in the stationary comparison. We have
$$
             2p\,\operatorname{Re} z(x_1,x_2)
                        =p^2+A(x_1,x_2)-B(x_1,x_2).
$$
This determines the distances between $P_x g$ by polarization. For two models covering the same labels, the [metric result](RULER.md) followed by the [profile lifting argument](RECORDS.md#4-erasing-the-dates) aligns all the retained tables by a common affine change of time, including when the distances have a shorter period than the full profiles. Indeed the only inputs of that lifting argument are a common nonconstant homogeneous metric quotient, simultaneous shift invariance and continuity of all the retained profiles. These hold for the two return tables. When the first vectors coincide there is no contrast. The aligned result still permits a global conjugation. Without a spectral orientation, reversing the parametrization and conjugating the underlying complex system are separate freedoms.

For a **specified finite reference** one can replace the whole continuum of data by [at most $\lfloor 9d^2/4\rfloor+2$ probabilities](RETURN-QUADRATIC.md), with calibrated dates and no dimension bound on a stationary competitor. The [alternative density construction](RETURN-FINITE.md) gives a more direct grid algorithm.

## 2. Proof at every depth

Products are reversed under adjunction, so $z(x^{\rm rev})=\overline{z(x)}$. Applying $B$ to the reversed list also gives the squared distance to the amplitude with the **last** label deleted. Let $u,v$ denote the two shorter amplitudes from deleting first and last. The quantities measured include
$$
  |z|^2,\qquad
  2\operatorname{Re}(\bar u z)=|z|^2+|u|^2-|z-u|^2,\qquad
  2\operatorname{Re}(\bar v z)=|z|^2+|v|^2-|z-v|^2.                  \tag{1}
$$

### Through the first nonreal amplitude

Start from $p$. As long as all shorter amplitudes of the reference are real and have already been shown to agree, (1) fixes $\operatorname{Re}z$ wherever $u\ne0$. This is a dense open set, since the analytic function $u$ equals $p$ on the diagonal. Extend by continuity. We know $(\operatorname{Im}z)^2$ everywhere. Thus if the next reference amplitude is identically real the rival agrees. If every order stays real we are done.

Suppose $n$ is the first order with nonzero imaginary part somewhere. A pointwise ambiguity between $z$ and $\bar z$ remains. Mere continuity of a square root does not prevent a change of sign across a zero. We must show that the choice is global even though **only the reference is assumed analytic**.

### The square of an overlap is itself a Gram matrix

Put $k=\lfloor n/2\rfloor$. For a $k$-tuple $a$ let $w_a=W_a g$ and let $D_a=|w_a\rangle\langle w_a|$, without normalization. These are vectors in the real Hilbert space of self-adjoint Hilbert–Schmidt operators. Their scalar products are known,
$$
                \operatorname{Tr}(D_a D_b)=|\langle w_a,w_b\rangle|^2
                                   = A(b,a^{\rm rev}).                              \tag{2}
$$
The right side is real analytic by the reference assumption, including when the actual competing operators are not analytic. Hence $a\mapsto D'_a$ for the competitor is real analytic as a Hilbert-space map. For a finite reference the proof is especially short. The span of the $D'_a$ has dimension at most the square of the reference dimension by (2). Choose a basis from this family. Its fixed Gram matrix is invertible, and the coordinates of any $D'_a$ are obtained by that fixed inverse times the analytic inner products in (2).

For completeness, in infinite dimension expand the analytic kernel locally about $(a_0,a_0)$ as $\sum c_{\alpha\beta}x^\alpha y^\beta$. The normalized forward differences of the Hilbert-valued map at $a_0$, of multi-order $\alpha$ divided by $\alpha!$, are Cauchy as the step tends to zero. Indeed their pairwise inner products are the corresponding two-variable differences of the kernel, tending to $c_{\alpha\alpha}$ even for two different steps. Let their limits be $v_\alpha$. Then $\langle v_\alpha,v_\beta\rangle=c_{\alpha\beta}$, and $\langle v_\alpha,D'_{a_0+y}\rangle=\sum_\beta c_{\alpha\beta}y^\beta$. The series $\sum v_\alpha x^\alpha$ converges absolutely in any smaller box by the coefficient bound on $c_{\alpha\alpha}$. Its distance squared from $D'_{a_0+x}$ is zero by the same expansion. This proves the assertion locally everywhere.

### Fixing a single sign

Write the full word as $b,a^{\rm rev}$ in the even case and $b,t,a^{\rm rev}$ in the odd case. Use $M=I$ or the fixed middle projection $P_t$. For fixed middle label, the function
$$
      F(a,b)=\langle D_a g,M D_b g\rangle
       =z(a)\overline{z(b)}\,\langle w_a,M w_b\rangle                              \tag{3}
$$
is real analytic in the two halves, in **both** models, by (2). Its last factor is the desired amplitude. The two prefactors are real and shared because their words are shorter. Thus $(\operatorname{Im}F)^2=(\operatorname{Im}F')^2$. The product of the sum and the difference of those two imaginary parts vanishes identically. The real analytic identity theorem on the connected domain makes one factor identically zero. Divide on the dense open set where the prefactors do not vanish and use continuity elsewhere. This gives a common sign for the entire even order, or for each fixed middle label in the odd case.

In the odd case fix one tuple with nonzero imaginary part. Translate it as a whole to every middle setting. The reference value stays constant. The rival imaginary part is continuous and takes values in a two-point set along that path. Its sign cannot change. Hence one sign works everywhere. For a stationary rival this last step is immediate. Choose the common conjugation convention once.

### Every later order

Suppose all shorter words now agree and the first nonreal order was $r<n$. In (1) the two real scalar products uniquely determine $z$ when
$$
                              \operatorname{Im}(\bar u v)\ne0.                      \tag{4}
$$
This analytic determinant is not identically zero. Choose an $r$-tuple with nonreal amplitude and with its last-deletion amplitude nonzero. This is possible by analyticity and the nonzero diagonal. Pad its first label at the beginning by $n-r$ extra copies. By idempotence, deleting the first entry preserves the nonreal $r$-amplitude. Deleting the last gives a real, nonzero $(r-1)$-amplitude. Thus (4) holds there, hence on a dense open set. Continuity gives the answer everywhere. Induction proves the theorem.


## 3. What the answer buys physically

**A sharp length.** For a reference with finite reachable dimension $d$, these two tables through $d$ suffice to determine the entire reachable system, including the preparation, every question and the translation group, up to unitary equivalence, simultaneous conjugation and any freedom in the dates. This also holds against larger stationary competitors. It follows by applying [the sharp product theorem](BOUNDARY.md#6-a-sharp-length-for-determining-an-entire-orbit) after the present result. The lower constructions there with all products agreeing through $d-1$ agree in both return tables through $d-1$ but differ at $d$, even with a ground preparation. This establishes sharpness at fixed coordinates. Conjugation at fixed time labels sends the generator to the negative of its conjugate, after removing the preparation energy. A ground may thereby become a top state. The data can establish whether the preparation lies at an extremum or in the interior.

**An even cheaper test for motion.** If ordinary two-answer statistics are available too, only the first return table at length two is needed to measure conditional speed. Write $L(t)=\Pr(+_0,+_t)$ and $u=P_0g/\sqrt p$. With the parallel comparison of [COMPARISON](COMPARISON.md#4-the-measured-change-including-the-comparison-convention) and under the domain conditions of [RECORDS](RECORDS.md#5-a-two-measurement-decision-about-change),
$$
            \operatorname{Var}_u(P_0 H P_0)
                =\lim_{t\to0}\frac{p L(t)-A(0,t)}{p^2 t^2}.                        \tag{5}
$$
This identity requires neither a ground nor analyticity. The numerator is nonnegative by projection onto the prepared direction in the transported yes space. As a numerical example the two four-level clocks at frequencies $1,3$ in [HIDDEN-SIGNS](HIDDEN-SIGNS.md#5-exactly-how-much-internal-motion-can-the-same-record-support) have identical ordinary records, even with feedback. At $t=\pi/2$ both give $L(t)=1/4$ whereas $A(0,t)$ is $1/16$ in the all-positive account and $1/8$ with one sign flipped. This is a calibrated finite-lag distinction, without relying on differentiating noisy data.

**Why the second table matters.** Take two three-level systems with energies $\{0,1,3\}$ and $\{0,2,3\}$. Prepare the zero-energy vector and use the rank-one projection onto the equal superposition of the levels. Both have $p=1/3$. For these projections an all-yes amplitude is $p$ times a product of the characteristic functions of the uniform energy law at successive lags, up to the lag sign convention. Reflecting the spectrum about $3/2$ preserves their moduli. Thus every entry of $A$ agrees at all lengths. At lag $\pi/2$ the characteristic values are $1/3$ and $\pm i/3$, respectively. The first-no joint return probabilities $B(0,\pi/2)$ are $4/81$ and $10/81$. This is a failure of $A$ alone, not a claim that $B$ is the only possible supplement.

**Why continuity can matter against arbitrary competitors.** Take two real rotating planes at frequencies $1,2$ with a fixed real $g$ perpendicular to them and complexify. Let $x_t$ be the normalized sum of the two rotating first axes. Let $a_t,b_t$ be the respective perpendicular rotating axes. Project onto the span of $(g+x_t)/\sqrt2$ and $(a_t+i b_t)/\sqrt2$. These are orthonormal. The first vectors are real. The imaginary part at third order comes from the second ray and is nonzero for some choices of the outer settings, because the two sine functions of relative time are independent. Now conjugate just the projection at certain middle labels, keeping the others unchanged. At order three the outer projected vectors are unchanged. Each amplitude is either the original or its conjugate according only to its middle label. All shorter amplitudes are real. Thus the two tables through three agree while no simultaneous conjugation works for a nonconstant choice. This discontinuous rival is outside the stated model. It illustrates the role of the middle-label argument.

## 4. What Lean verifies

[Theorem `ModularTime.ReturnTest.certify`](ModularTime/BackStationary.lean) proves the equivalence at every finite depth for a finite-dimensional stationary reference against arbitrary strongly continuous projectors. [The experiment](ModularTime/BackExperiment.lean) uses norms of the projected branches with the actual rank-one last projection. [The group argument](ModularTime/BackOrbit.lean) derives analyticity from finite dimension and strong continuity, using the [averaged-vector argument](ModularTime/BackMotion.lean) and [a linear differential equation](ModularTime/BackAnalytic.lean). [The Gram argument](ModularTime/BackTransfer.lean) works in an unrestricted rival space by testing finite real relations among dyads, including a [trace-square identity](ModularTime/BackOuter.lean) and [finite-span reduction](ModularTime/BackGram.lean). The key [weighted analyticity](ModularTime/BackPaired.lean), [sign choice across different middle dates](ModularTime/BackCenter.lean) and [induction](ModularTime/BackInduction.lean) are all part of this proof.

The infinite-dimensional reference extension, erased-date reduction, speed application and full-orbit corollary are mathematical arguments in the notes. They are outside this Lean theorem. The discrete examples are also checked in [the return-test script](verification/return_test.py).

## 5. Existing results and distinction

The measurement of relational complex invariants is established. [Oszmaniec, Brod and Galvão](https://arxiv.org/abs/2109.10006) use multi-state interference to access Bargmann invariants. [Ogawa, Kobayashi and Tomita](https://arxiv.org/abs/1912.10222) discuss complex weak values and postselection. Conjugate phase retrieval is an established inverse problem, including [real frames](https://arxiv.org/abs/1709.08836) and [Paley–Wiener functions](https://arxiv.org/abs/1910.12975). [Burgarth and Yuasa](https://arxiv.org/abs/1104.0583) study system identification under input-output access. [Saha, Xu and Cabello](https://arxiv.org/abs/2610.03168) study the independent problem of certifying ideal measurements.

The proposed result here concerns two specified outcome strings with one final trusted projection. Its useful features are the same-depth complex recovery, the absence of a spectral orientation requirement and the lack of an analytic or dimension bound on the competitor. These comparisons do not establish priority. This theorem assumes a pure preparation that can be tested coherently. Purifying a mixed source in a mathematical description does not give the laboratory a projection onto that purification.

