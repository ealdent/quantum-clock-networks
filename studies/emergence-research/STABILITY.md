# A timing error bound from imperfect comparisons

**A known bound on the phase accumulated across the sampled window changes the inference problem.** In the generic finite experiment of [RECOVERY](RECOVERY.md), a small error in the *observed overlap table* then forces an error of at most the same order in the relative durations. The two models can have different dimensions. The competing spectrum may contain arbitrarily many extra frequencies or a continuous part. Replacing the phase bound by a mean-square speed bound can destroy this linear estimate, even for pure states.

All rates in this note are for a fixed true experiment. The constants can deteriorate as the true dates approach an ambiguous list, a transition becomes invisible or the prior bounds grow. There is no uniform precision guarantee covering all generic clocks. [PRECISION](PRECISION.md) explains the unbounded-window obstruction.

## 1. Statement

Let $z(S,u)_j=\exp(2\pi i u S_j)$ and $V(S,u)=z(S,u)z(S,u)^*$. Suppose the true table is $G=\int V(T,u)\,d\mu(u)$, for a positive probability measure with $D$ distinct frequencies counting zero, two rationally independent. Include zero even if its weight is zero. For almost every $n\ge2D$ tuple of dates $T$, choose two distinct reference ports $o,p$. For any compact frequency set $K$ and any compact set of date lists $\mathcal W$ with $S_o=T_o,\ S_p=T_p$, there exists a finite $C$ such that
$$
 \boxed{\quad
 \|S-T\|_\infty\le C\left\|\int V(S,u)\,d\nu(u)-G\right\|_\infty ,
 \qquad S\in\mathcal W,\quad\nu(K)=1 .
 \quad} \tag{1}
$$
Here $\nu$ is any positive probability measure. The right hand norm is the largest absolute entry of the difference. No order, matched frequencies, noise model, or preliminary extraction of phases is assumed. If the true and proposed tables each fit the same measured array within $\eta$, the timing error is at most $2C\eta$.

The probability normalization costs nothing for density-matrix overlaps. The mass is the common diagonal $\operatorname{tr}R^2\le1$. Add its deficit at zero, adding a constant to the entire table. With distances alone, the normalized table is $1-\tfrac12\|X_i-X_j\|_2^2$. A common unknown offset likewise disappears by subtracting one diagonal entry and adding one. This transformation can cost a factor of two in the entrywise error.

### Which time scale has to be known?

The two matched dates just fix the affine freedom. A sufficient physical promise is a bound on $|u|\max_{i,j}|S_i-S_j|$ for all active rival frequencies, **invariant under change of units**. To see this, first scale the rival dates by their diameter and subtract one of them. They and the rescaled frequencies then lie in compact sets. If the data approach $G$, the normalized separation of the two selected ports stays bounded away from zero. Otherwise their observed entry would approach one by the frequency bound. The true entry differs from one for distinct dates since the two independent phases cannot both repeat. Now match the selected ports, allowing reflection. The recalibrated dates and frequencies still stay bounded. An exactly constant rival is excluded near $G$ by the same argument. This gives (1) for sufficiently small residual, with time expressed in units of one observed interval.

The proof also handles an exactly stationary law if its actual dates pass the tests below. It does not condition an almost-everywhere theorem on a measure-zero equal-mean constraint.

## 2. What the proof needs from the true clock

Write $F=\{0\}\cup\operatorname{supp}\mu$ and $W=\operatorname{span}_{\mathbb C}\{z(T,f):f\in F\}$. Use the following tests.

1. The $D$ phase vectors are independent. The only unit-modulus lines in $W$ are the indicated lines, and a two-by-two block of products satisfies the integer independence condition of [RECOVERY, section 1](RECOVERY.md). This ensures every rival schedule able to represent all the phase lines agrees up to calibration.
2. For each $f\in F$, the derivative $\partial_u z(T,f)$ is outside $W$.
3. For a nonzero outermost frequency $w$ (a maximum or minimum), if $v$ is real and $i z(T,w)\odot v\in W$ then $v$ is constant. The symbol $\odot$ denotes componentwise product.

The first holds generically by the exact theorem. For the second, the functions $e^{2\pi i f t}$, augmented by $t e^{2\pi i f_0t}$ for any one $f_0\in F$, are linearly independent. The extra term is unbounded in absolute value, and a finite sum of phases is bounded. For the third divide by $i z(T,w)$ and take the conjugate. The combined frequency list $(F-w)\cup(w-F)$ has $2D-1$ elements since the two sets intersect only at zero. Independence of its sampled vectors forces both representations of $v$ to be constant.

In these last two arguments a linearly independent family of $r$ analytic functions stays independent on almost every list of $r$ or more evaluation points. One can choose the points successively. As long as the evaluation vectors span a proper subspace, a nonzero linear functional annihilating that subspace gives a nonzero analytic function. Its zeros are isolated, so the next evaluation increases the dimension almost surely. Measurability follows from the minors. Thus the two new tests cost no further samples.


## 3. The separating measurements on a table

Let $B$ be a linear projection with kernel $W$ and choose dual rows $\ell_f z(T,g)=\mathbf1_{f=g}$. The following linear tests act on a matrix $M$.
$$
 Q(M)=\operatorname{tr}(B M B^*),\qquad
 A_f(M)=\ell_f M\ell_f^*,\qquad H_f(M)=B M\ell_f^* .
$$
Take the real part of the scalar tests if necessary. At $V=zz^*$ these return $\|Bz\|_2^2$, $|\ell_f z|^2$ and $Bz\,\overline{\ell_f z}$. They give $0,\mu(\{f\}),0$ on $G$. All are bounded in finite dimension.

**Schedules away from the truth.** For each fixed $S\ne T$ in the calibrated set, some nonzero true line $f$ is missing among the phase vectors at $S$. Otherwise choose one frequency for each such line and use zero for the constant. Taking ratios relative to the first port gives the product congruences, and the two fixed ports force the unique lift to be $T$. At any $u$ with $Q(V(S,u))=0$, the vector lies in $W$ and must be another true line, so $A_f(V(S,u))=0$. Write $m_f=\mu(\{f\})>0$. Compactness of $K$ gives a finite $b>0$ with
$$
 A_f(V(S,u))-bQ(V(S,u))<m_f/2
$$
for every $u\in K$. For example, on the closed set where $A_f\ge m_f/2$, $Q$ has a strictly positive minimum unless that set is empty. The strict inequality persists uniformly on a neighborhood of $S$. The same test on $G$ gives $m_f$. Integration proves a positive lower bound on the error there.

**Schedules near the truth.** Put $\Delta=S-T$. Let $P$ be the real-linear operation subtracting the affine function of $T$ that agrees with a vector at ports $o,p$. It kills constants and $T$ and has $P\Delta=\Delta$. By test 3 the real-linear map
$$
 v\longmapsto B(2\pi i w z(T,w)\odot v)
$$
has kernel precisely the constants. Thus a real-linear map $L$ exists on the output such that the composite equals $P$. Define $R=L H_w$, $A=A_w$. Consider the error
$$
 E(S,u)=R(V(S,u))-A(V(S,u))P(S-T).
$$
At $(T,f)$ for each $f\in F$ this error and its **whole first derivative** vanish. For $f\ne w$, both factors in the product defining $H_w$ vanish and $A=0$. At $f=w$ the derivative of $H_w$ in direction $(v,h)$ equals $B(2\pi i z(T,w)\odot(wv+hT))$. Applying $L$ returns $Pv$ since $PT=0$. The second term supplies the same derivative.

Now $(S,u)\mapsto(\Delta,Bz(S,u))$ has injective derivative at each $(T,f)$ by test 2. It controls the displacement from that point locally to first order. There are no other zeros of this map. A zero would give a phase line in $W$ and the same two-date product test, with dates fixed, would force $u$ equal to its true frequency. The second-order Taylor estimate and compactness therefore give
$$
 \|E(S,u)\|\le C_0\big(\|\Delta\|^2+Q(V(S,u))\big)
$$
throughout the compact domain. For $N=\int V(S,u)\,d\nu(u)$, integration gives
$$
 \|R(N)-A(N)\Delta\|\le C_0\big(\|\Delta\|^2+Q(N)\big).
$$
Use $R(G)=Q(G)=0$ and $A(G)=m_w>0$. For $\|\Delta\|\le1$ this yields $m_w\|\Delta\|\le C_1\|N-G\|+C_0\|\Delta\|^2$. Absorb the last term near the truth. A finite cover by this neighborhood and the earlier separating neighborhoods proves (1).

A linear rate is the strongest general claim of this kind. With the generator fixed, vary one uncalibrated date slightly. The table varies at most linearly in that displacement.


## 4. What survives for the hidden spectrum?

For $\|N-G\|\le\eta$, the estimated durations have error $O(\eta)$. Replacing $S$ by $T$ in the competing kernel therefore changes the error by at most $O(\eta)$ on the bounded frequency window. Divide the window into nearest-line cells $K_f$ with a fixed rule at ties. The function $Q(V(T,u))$ is bounded below by a positive constant times $\operatorname{dist}(u,F)^2$ by test 2, the exact zero set and compactness. Therefore
$$
 \sum_{f\in F}\int_{K_f}(u-f)^2\,d\nu(u)=O(\eta).
$$
For a fixed $f$, $H_f(V(T,u))$ vanishes on all true lines. At $f$ its frequency derivative is the nonzero vector $B\partial_u z(T,f)$. At every other line the derivative is zero because both factors vanish. Taylor expansion inside the cells now gives $\int_{K_f}(u-f)\,d\nu(u)=O(\eta)$. Using $A_f$ next yields $|\nu(K_f)-\mu(\{f\})|=O(\eta)$.

Thus each positive cluster has a linearly accurate **centroid** and **total weight**. Moving every point to its nearest true line and then balancing those weights costs $O(\sqrt\eta)$ in mean absolute displacement, the Wasserstein-1 distance. Splitting each of two opposite atoms equally to their left and right at distance $h$ changes the kernel only by $O(h^2)$ while moving that mass distance $h$. For a pure quantum realization, split one occupied energy into two equally weighted neighbors at $\pm h$. Its amplitude contribution acquires a cosine factor, so the same rates apply when its gaps are isolated. A promise of bounded support still allows a tiny distant line. There is no corresponding bound on the most distant individual frequency.

## 5. Prior results and verification

Positive spectral recovery has a substantial literature. [Candès and Fernandez-Granda](https://arxiv.org/abs/1203.5871) study sparse recovery from low frequencies. [Fernandez-Granda](https://eurasip.org/Proceedings/Ext/SampTA2013/papers/p145-fernandez-granda.pdf#page=2) develops local estimates for support and mass. [Eftekhari et al.](https://arxiv.org/pdf/1804.01490#page=4) prove stability for positive sources, including generalized Wasserstein estimates. [Diederichs](https://arxiv.org/abs/1905.08005) analyzes well-posedness with constraints on exponential sums. Related calibration problems include [large sensor position errors](https://www.sciencedirect.com/science/article/abs/pii/S0165168401001219) and [self-calibration of acoustic arrays](https://ieeexplore.ieee.org/document/9918024/). Spectral estimation from known samples, calibration against a nominal array and simultaneous inference of unrestricted scalar dates and spectral measure differ in what the reader is supplied. The use of nonnegative tests with quadratic zeros has strong prior precedent.

The proposed step here is the **timing** estimate in (1) with all locations unknown up to two reference readings and the comparison against any positive measure in the window. The extreme-frequency derivative cancels both mass and frequency changes of the competing measure. The same fit can have worse accuracy for the individual split lines. See [the consequences of replacing the window by an energy bound](TAILS.md).

[StableDates.lean](ModularTime/StableDates.lean) proves (1) for the defined integral kernels, with compact frequency and calibrated date sets quantified *after* the generic dates. The formal bound uses the maximum entry norm. [Windowed](ModularTime/Windowed.lean) states the deterministic conditions, [Certificate](ModularTime/Certificate.lean) the differential criterion, and [GenericSample](ModularTime/GenericSample.lean) and [Transfer](ModularTime/Transfer.lean) the generic evaluation lemma. [OneSide](ModularTime/OneSide.lean) proves the phase condition by extending a real-valued relation to all times, with the duplicated zero frequency allowed. The change of units, the normalization for mixed-state distances and the extra cluster consequences in section 4 are written arguments.

