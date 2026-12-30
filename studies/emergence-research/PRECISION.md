# The limits of reading time from states

Three different kinds of data behave differently.

* The **whole range** of a nonconstant continuous homogeneous clock determines its parameter up to an affine change and any exact periods. See [RULER](RULER.md).
* A **generic finite list** of exact readings can already determine relative durations under much stronger dynamics. See [RECOVERY](RECOVERY.md). But countably many exact common readings, dense on both orbits, can leave different clocks indistinguishable. An exact stationary mean, even with equal weights, need not cure that ambiguity.
* At **any positive tolerance**, a fixed, known Hamiltonian with no exact returns can allow every order and arbitrarily different relative durations, preserving the entire list of probabilities and the mean exactly. This applies even to finite examples in which the mean generates the motion by the thermal-time prescription.

Here all readings carry labels. Predictions about order assume that one can examine the reading at each label. An orientation, a rate and a reference epoch are extra information wherever they are used.

## 1. Dense exact data can miss the difference

Use angular frequencies in this section and define
$$
 \psi_a(t)=\left(1/2,e^{it}/2,e^{iat}/\sqrt2\right).
$$
For every irrational $a$, the $a$ and $a+1$ models have a countable set of common readings, dense on both trajectories. The first coordinate fixes the ray phase. Equality at $t,s$ requires $t-s=2\pi k$ and $at-(a+1)s\in 2\pi\mathbb Z$, equivalently
$$
 t=2\pi(ak+\ell+k),\qquad s=2\pi(ak+\ell),\qquad k,\ell\in\mathbb Z.
$$
Both lists of dates are dense by irrationality. The models have equal closures. They predict **orthogonal** states at the same calibrated time $\pi$. An affine identity of the full orbits would force unit slope from the first moving coordinate, incompatible with the second. [Returns.lean](ModularTime/Returns.lean), [TwoRates.lean](ModularTime/TwoRates.lean)

For $a=\sqrt2$, write $m=\ell+k$, $\theta=2\pi\sqrt2$. The moving phases at the common readings are $e^{i\theta k}$ and $e^{i\theta m}$. Choose the two integers independently on $\{0,1,-1\}$ with probabilities
$$
 p_0=\frac{-\cos\theta}{1-\cos\theta},\qquad
 p_1=p_{-1}=\frac1{2(1-\cos\theta)}.
$$
The probabilities are positive and the phase means vanish. All nine states, all probabilities and the mean $\operatorname{diag}(1/4,1/4,1/2)$ match. [Nine.lean](ModularTime/Nine.lean) This already gives a stationary ensemble. A sharper example follows.

## 2. Eight equal-probability readings, a sharp obstruction for two specified clocks

Use the same energy basis and the same seed $R$ with three nonzero off-diagonal entries above the diagonal. Compare
$$
 H_+=\operatorname{diag}(0,1,\sqrt2),\qquad H_-=\operatorname{diag}(0,1,-\sqrt2)
$$
using the convention $X_t=e^{itH}R e^{-itH}$. The first moving phase is calibrated and common. The match condition is exactly
$$
 t=\pi(p+q/\sqrt2),\qquad s=\pi(-p+q/\sqrt2),\qquad p,q\in\mathbb Z.
$$
This follows by adding and subtracting the two phase congruences. Take three independent fair bits $b_1,b_2,b_3$ and put
$$
 (p,q)=b_1(1,0)+b_2(0,1)+b_3(1,2).
$$
Each date in either list is distinct. The two lists cannot be related by an affine map, since the first two nonzero basis increments would require opposite slopes. Even the two orders differ after allowing reversal. Under the plus clock the three bits contribute increments $\pi,\pi/\sqrt2,\pi(1+\sqrt2)$ to time. Each kills the average of one of the frequencies $1,\sqrt2,\sqrt2-1$. Thus both models produce **the very same eight labeled matrices**, each with probability $1/8$, with mean $\sigma=\operatorname{diag} R$. Translating the entire list by any matched time pair works as well. [Eight.lean](ModularTime/Eight.lean), [Shared.lean](ModularTime/Shared.lean)

For example, choose a pure seed with populations $(1/6,1/3,1/2)$. Now $\sigma$ is nondegenerate and at the common calibrated time $\pi/(2\sqrt2)$ the two predictions are orthogonal. Either account admits a stationary purification with opposing generator on the purifying register. In the Schmidt basis the effects for the shared finite ensemble are $w_i(\sigma^{-1/2}X_i\sigma^{-1/2})^\top$. They are positive, sum to the identity on the support and steer the desired states. This last observation is the ordinary [Hughston–Jozsa–Wootters construction](https://doi.org/10.1016/0375-9601(93)90880-9). It imposes no extra restrictions on how the measurement is built. In particular, it does not assert a covariant continuous readout or a conserved measurement interaction.

### Divisibility

For these two generators and phase-aligned seeds, **any** such uniform stationary list, even with repetitions, has size divisible by eight. For differently translated seeds the same assertion follows by choosing one common reading as the new origin on both sides. The result requires all three gaps active. It does not assert a universal minimum for other spectra or nonuniform weights.

Write $z=e^{i\pi/\sqrt2}$. This is a value of $(-1)^{1/\sqrt2}$ and is transcendental by the [Gelfond–Schneider theorem](https://www.mathnet.ru/links/c0cf84a10d83188958c7ee31f49617b3/im4924.pdf#page=1). The three vanished phase sums are
$$
 \sum_i(-1)^{p_i}z^{q_i},\qquad
 \sum_i(-1)^{q_i}z^{2p_i},\qquad
 \sum_i(-1)^{q_i-p_i}z^{2p_i-q_i}.
$$
Clearing negative powers gives integer polynomials. Each must vanish identically, hence vanishes at every nonzero argument. Evaluate the first at $1,-1,i,-i$, the second at $1$ and the third at $i,-i$. These are the seven nonconstant character sums of the residues $(p\bmod2,q\bmod4)$. The residues have equal counts, proving the claim. Lean proves the expansions and divisibility **with transcendence as an explicit input**. No transcendence theorem is needed for the matching upper construction. [Signed.lean](ModularTime/Signed.lean), [Parity.lean](ModularTime/Parity.lean)

## 3. Finite precision with exactly conserved probabilities and mean

Fix a finite unitary orbit with stationary average $\sigma$ under a list of dates $T_i$ and positive weights $w_i$ summing to one. Write $x_i=X_{T_i}-\sigma$ and let $W$ be the real linear span of the **whole centered orbit**. Suppose the finitely many $x_i$ span $W$. Use the Hilbert–Schmidt norm, or any norm for which the motion is isometric.

**Theorem.** For every $\epsilon>0$ there is a finite $K$ such that for every list of target times $Y_i$ there are dates $S_i$ with
$$
 \max_i|S_i-Y_i|<K,\quad
 \max_i\|X_{S_i}-X_{T_i}\|<\epsilon,\quad
 \sum_i w_i X_{S_i}=\sigma.
 \tag{1}
$$
This uses the original seed, generator and weights. The constant can depend on the reference experiment and tolerance, and is independent of the target dates. In particular, take the targets at arbitrarily large multiples of any proposed schedule. Its order holds eventually and its normalized durations can be approached arbitrarily well. One can translate the origin in these comparisons. A bounded absolute observation window changes this conclusion.

### Proof

On $W$ the motion $U(t)$ is a linear isometry. Its derivative at zero is $A=i[H,\cdot]$ in the indicated convention. The constant part of the orbit is exactly $\sigma$, since the stationary average agrees on each equal-energy block with the seed. The centered orbit consists of nonzero modes. The derivative has no kernel there and is invertible on $W$. Thus the $w_iAx_i$ span $W$.

1. In the finite product $W^n$ the trajectories $(U(r_i)x_i)_i$ have compact closure. Take a finite $\delta$-net of orbit values at shift lists $h^1,\ldots,h^m$. For any target shift $Y-T$, pick $h^j$ approximating that orbit value. Subtract $h^j$ from the target shift. Isometry shows the resulting list $r$ returns every $x_i$ within $\delta$ of itself and differs from the target shift by a uniformly bounded amount.
2. The map
$$
 (a,z)\longmapsto \left(\sum_i w_i U(a_i)z_i,\ z\right)
$$
has a surjective derivative at $(0,x)$. The lower block is the identity and the upper left block has columns $w_i A x_i$. The local surjection theorem therefore permits, for every $z$ sufficiently close to $x$, small $a_i$ such that the first component is **exactly** the desired original average. Equivalently, solve using a basis of those columns with the remaining $a_i$ fixed at zero. The corrections and the final changes of readings are at most a constant times the initial error. A small change of target average can be included in the same estimate.
3. Choose $\delta$ small enough for this correction with final error $<\epsilon$. Apply it to $z_i=U(r_i)x_i$ and set $S_i=T_i+r_i+a_i$.

[Balance.lean](ModularTime/Balance.lean), [Corrections.lean](ModularTime/Corrections.lean), [Precision.lean](ModularTime/Precision.lean), [RateRepair.lean](ModularTime/RateRepair.lean) prove this for real isometric linear motion, with the derivative and spanning hypotheses explicit. Substitution of the quantum model and the spanning argument below are written mathematics. The Lean theorem uses target **shifts**, equivalent to (1) by subtracting the fixed original dates.


### The hypothesis is attainable even for a clock generated by its own mean

For $m$ distinct positive visible gaps, $W$ has dimension $2m$. Each frequency contributes its nonzero cosine and sine matrices on its own energy-difference entries, and these real pairs are independent. Take $2m$ translated copies of any stationary list with positive weights. Choose offsets $0,h,\ldots,(2m-1)h$ with all signed gap phases distinct (any sufficiently small $h>0$). Following just one reading across the copies gives a nonsingular Vandermonde matrix, hence spanning. Translations preserve the stationary mean.

In fact the eight dates in section 2 already work. Order the signed columns as $\pm 1,\pm\sqrt2,\pm(\sqrt2-1)$ with the positive first in each pair. Use rows $(p,q)=(0,0),(1,2),(0,1),(1,3),(1,0),(2,2)$. Regard the expressions in the divisibility proof and their inverse phases as Laurent monomials in $z$. Substituting $2$ for $z$ gives determinant $455625/256$. Hence the determinant is a nonzero Laurent polynomial and does not vanish at the actual transcendental $z$. [Exact arithmetic check](verification/recovery.py)

Choose now the pure seed with populations $p_j=e^{-E_j}/\sum e^{-E_k}$ for $(E_1,E_2,E_3)=(0,1,\sqrt2)$. Then $-\log\sigma=H_++\text{constant}$, generating precisely this orbit up to the sign convention for modular time. With this prescription and the exact mean fixed, any pair of exact matrices fixes their elapsed time uniquely by two nonzero coherences with irrational frequency ratio. The second generator in section 2 is excluded under this prescription. **Equation (1) still applies.** A known modular generator, exact stationary mean, exact outcome probabilities and arbitrarily precise but imperfect state readings can leave the order wholly open without a range constraint.

This is also compatible with the generic results for unknown generators. Start with a stationary list containing any prescribed generic sublist as in [RECOVERY, section 2](RECOVERY.md). Add a spanning stationary list with a positive share of the probability. For each new schedule the correction can be made using only the spanning part, since its weighted derivative is onto. One may choose the other dates in a small open neighborhood of their approximate returns, avoiding their null exceptional set, and compensate the resulting small average error. Both finite experiments can therefore be exactly identifiable in isolation and arbitrarily close as lists of matrices while disagreeing about relative time.

### How far away must one look?

Measure shifts $x$ in cycles of the first transition in the preceding example. For $0<\delta\le1$ and every target $y$, there are integers $p,q$ with
$$
 |p-y|\le 5/\delta,\qquad |\sqrt2 p-q|<\delta .
$$
Set $\lambda=1+\sqrt2$ and take the first $n$ with $\lambda^n>1/\delta$. Start at $p=\lfloor y/\lambda^n\rfloor$, $q=\lfloor\sqrt2 p\rfloor$. Iterate $(p,q)\mapsto(p+q,2p+q)$ exactly $n$ times. Each step divides the absolute phase error by $\lambda$. The accumulated displacement from the desired rescaled target is at most $2\lambda^n-1$. This proves the stated bound. Integer shifts leave the first phase fixed, and $|e^{2\pi i r}-1|\le 2\pi|r|$ bounds the other two errors. The linear estimate on the mean correction therefore gives $K\le C/\epsilon$ for small $\epsilon$.

Conversely if $|x-p|,|\sqrt2 x-q|\le\delta$ and $p\ne0$ then
$$
 1\le |2p^2-q^2|\le(1+\sqrt2)\delta\,\big(2\sqrt2|x|+(1+\sqrt2)\delta\big).
$$
For fixed nonzero coherences an error $\epsilon$ in Hilbert–Schmidt norm bounds both phase errors in turns by a fixed multiple of $\epsilon$, using $|e^{2\pi i r}-1|\ge4\operatorname{dist}(r,\mathbb Z)$. Hence each sufficiently accurate shift either has $|x|=O(\epsilon)$ or $|x|\ge c/\epsilon$. Put a target midway across this forbidden interval. Even one reading then needs worst-case adjustment at least a constant times $1/\epsilon$. The uniform covering radius in (1) has order **$\Theta(\epsilon^{-1})$** for this example.

[Pell.lean](ModularTime/Pell.lean) proves both arithmetic inequalities. [Scale.lean](ModularTime/Scale.lean) proves the corrected upper bound under the integer-shift estimate. The conversion between matrix norm, phase tolerances and the lower bound on the covering radius is given above.

Recurrence itself and its quantitative study are established. Compare [Kotowski and Oszmaniec](https://arxiv.org/abs/2601.10409) and [Gupta and Short](https://arxiv.org/abs/2604.14995), including their different choices of what must return. The project's [chronology study](../../processed/clock-emergence/chronology/README.md) already observed arbitrary apparent order at finite precision over unrestricted gaps. Positive trigonometric quadrature also has its own literature, including [Kunis on mobile sampling](https://arxiv.org/abs/2608.11915). The additional point of (1) is a *prescribed* list of weights, a *prescribed* mean imposed exactly, every target schedule and uniformly small changes of the corresponding states. Ordinary approximate returns leave a residual in that mean.

## 4. A usable bounded test for four measured phases

Now use turns instead of radians. Suppose one already has four phase estimates $p,q,r,s$, laid out row by row, for a two-frequency by two-duration table of products of real numbers. Assume their errors modulo one are at most $\delta$ and each unwrapped product has absolute value at most $B$. The exact table has determinant zero. For candidate integer shifts $i,j,k,l$ it is necessary that
$$
 |p+i|,\ldots,|s+l|\le B+\delta,\qquad
 |(p+i)(s+l)-(q+j)(r+k)|\le 4B\delta+2\delta^2.
$$
Enumerate that finite set. With one surviving tuple, under the fitting assumption the shifts are unique and each entry of any two fits differs by at most $2\delta$. No survivors refute the bounds or the model. Several survivors give an inconclusive test.

A sufficient condition for uniqueness is that for every nonzero integer vector $(a,b,c,d)$ with maximum absolute entry at most $2(B+\delta)$,
$$
 \operatorname{dist}(ap+bq+cr+ds,\mathbb Z)>8B\delta+4\delta^2 .
$$
Indeed subtract two candidate determinants. Their quadratic terms in the observations cancel. The constant term is an integer, and the other four coefficients are the differences of the shifts up to permutation and signs. [NoisyLift.lean](ModularTime/NoisyLift.lean)

This is conditional on phase estimation and matching. It supplies neither a stability theorem for finding the hidden phase vectors from a noisy overlap matrix nor a prior bound on the number of elapsed cycles. Both issues affect an experiment. [Recovery checks](verification/recovery.py) separate a numerical search for phase vectors from the bounded integer test.

