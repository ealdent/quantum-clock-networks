# What a nearly passing comparison certifies

**Candidate theorem, including a sharp change of exponent.** Test two independently prepared copies of a pure state with the single projection $R$ of [the comparison clock](COMPARISON.md). Let $r$ be the probability of rejection. The stationary ground is $g$, the normalized input is $x$, the ground probability is $a=|\langle g,x\rangle|^2$, and $s=1-a$. Use the projective distance
$$
        d(x,y)=\sqrt{1-\frac{|\langle x,y\rangle|^2}{\|x\|^2\|y\|^2}} .
$$
This is the trace distance of the two pure states, with maximum one. For $a\in(0,1)$ let $f_{a,t}$ denote the normalized reading at date $t$ with that ground probability. Let $\mathcal C$ contain $g$ and all those reading rays at all dates and probabilities.

| Information about the input | What follows for some ray or date |
|---|---|
| No additional information | $d(x,\mathcal C)\le (2r)^{1/4}$ |
| $s>0$ | Some exponential ray $h$ has $s\,d(x,h)^2\le2r$ |
| $0<a<1$ | Some $t$ has $(1-a)d(x,f_{a,t})^2\le 2(1+\sqrt{2/a})^2 r$ |
| $a=1/2$ | Some $t$ has $d(x,f_{1/2,t})^2\le36r$ |

The first and last **exponents** are optimal. The numerical constants need not be. For example at $a=1/2$, $r\le10^{-6}$ puts a state within $0.006$ of the clock line. Even without a lower bound on $a$ we can still recognize the union of all passing rays. The exponent changes because some nonstationary states approach the stationary ground in a way that the first-order test barely sees.

The probability here is the underlying probability of an ideal binary measurement. A single yes outcome cannot certify a small $r$. The result uses a known comparison on a known pair of copies. It assumes neither an input Hamiltonian nor an upper energy cutoff. The ground probability for the calibrated conclusion must be supplied or measured. [Recovery of the ground from the comparison operator](OPERATOR.md) is a separate question.

[Proofs in Lean](#7-proof-and-prior-art-boundaries) · [What this means for a measured duration](#5-from-a-state-certificate-to-a-time-certificate) · [Checks](verification/noise.py)

## 1. The kernel and the two copies

In the uniform model use $\mathcal H=\mathbb Cg\oplus L^2(\mathbb R_+,dx)$ and write a ray by giving its atom and continuous parts. For $|w|<1$ put
$$
 \sigma_w=\frac{1-w}{1+w},\qquad c_w=\frac{1+w}{\sqrt2},\qquad
 k_w=(0,c_w^{-1}e^{-\sigma_w x}),\qquad h_w=g+c_w k_w .
$$
Here $x$ in the exponential is the spectral variable. In this section $f$ denotes the state under test. The right half-plane and the unit disk are in bijection, by the displayed fractional transformation and its inverse of the same form. Direct integration gives
$$
  \langle k_v,k_w\rangle=(1-\bar v w)^{-1},\quad
  \langle g,k_w\rangle=0,\quad
  f_{a,t}=\sqrt a\,(1,\exp[-(a/(2(1-a))+it)x]).
 \tag{1}
$$
The span of $g$ and all $k_w$ is dense. The comparison accepts exactly the closed linear span of $g\otimes g$ and the $h_w\otimes h_w$. Indeed the latter are the functions $\exp[-\sigma_w(x+y)]$. At any fixed real part $>0$, orthogonality for all imaginary parts annihilates the Fourier transform of the amplitude on sums times the damping factor and sum measure. This is a finite complex measure by Cauchy–Schwarz, so it vanishes. The same proof works on one copy.

The following argument uses just these properties. Two Hilbert spaces, an inner-product preserving rule for forming simple tensors, the one-copy Gram identities, totality and the closed span specify the mathematical problem. The proof allows **any** $\xi$ in the accepted span with $r=\|f\otimes f-\xi\|^2$. Taking $\xi=R(f\otimes f)$ gives the exact measured rejection probability.

## 2. Balancing the continuous part

For $|z|\le1$ put
$$
      \phi_z(w)=\frac{w-z}{1-\bar z w},\qquad D=1-|z|^2,\qquad
      T_z g=0,\quad T_z k_w=\phi_z(w)k_w.
$$
These prescriptions give contractions. In fact,
$$
   \|T_z f\|^2+|\langle g,f\rangle|^2+D|\langle k_z,f\rangle|^2
       =\|f\|^2,\qquad \langle g,T_z f\rangle=0 .
 \tag{2}
$$
On the boundary take $k_z=0$. For interior $z$, subtract the Gram matrices before and after applying the rule. The difference on continuous vectors has entries
$$
  \frac{1-\overline{\phi_z(v)}\phi_z(w)}{1-\bar v w}
        =\frac{D}{(1-\bar v z)(1-\bar z w)}.
$$
This proves (2) on finite combinations and ensures well-definedness even if a combination vanishes. Extend by continuity. On the boundary $\phi_z(w)=-z$. The dependence of $T_z f$ on $z$ is continuous on the closed disk by uniform contraction and density.

Take $\|f\|=1$, write $A=\langle g,f\rangle$, $u=f-Ag$, $s=\|u\|^2>0$. There exists an interior $z$ with
$$
                         \langle f,T_z f\rangle=0.
 \tag{3}
$$
Indeed this continuous function equals $-sz$ on the boundary. If it had no zero it would have a continuous logarithm on the disk, impossible on the boundary. One elementary proof of the logarithm step uses uniform continuity and a strictly positive minimum modulus. Subdivide each radius into the same sufficiently large number of equal parts. The successive ratios are in the open right half-plane. Sum their principal logarithms starting with one logarithm of the central value. At a maximum of the imaginary part on the boundary a small positive rotation must increase it, a contradiction. This is a version of conformal centering, with the topology included in the Lean proof.

At this $z$ let $\ell=\langle k_z,f\rangle$ and $E=\|T_z f\|^2=s-D|\ell|^2$. Two different pieces of the rejection now control the fit. One limits $E$, the mismatch in the shape of the continuous component up to a complex scalar. The other fixes its amplitude and phase relative to the atom.


## 3. The two-copy estimate

Suppose $M$ is a bounded operator and $X,Y$ are orthogonal with $Y\perp f$. Suppose also that every generating ray $h$ satisfies
$$
         \langle Y,Mh\rangle\langle X,h\rangle=
         \langle X,Mh\rangle\langle Y,h\rangle .
$$
This holds in particular if each generating ray is an eigenray of $M$. Form
$$
   V=M^* Y\otimes X-M^* X\otimes Y+X\otimes M^* Y-Y\otimes M^* X .
$$
It annihilates the entire accepted span. The first two terms are orthogonal, as are the last two, so $\|V\|\le 2\sqrt2\|M\|\|X\|\|Y\|$. Evaluating against $f\otimes f-\xi$ gives
$$
 |\langle Y,Mf\rangle|^2|\langle X,f\rangle|^2
      \le 2\|M\|^2\|X\|^2\|Y\|^2 r .
 \tag{4}
$$

**First use.** Take $M=T_z$, $X=u$, $Y=T_z f$. Both vectors are perpendicular to $g$. The hypothesis holds on $h_w$ by the eigenvalue rule on $k_w$ and on $g$ by $T_zg=0$. Equation (3) gives the other orthogonalities. Thus
$$
                         s E\le 2r .
 \tag{5}
$$
Here cancellation of $E$ is needed only if $E>0$.

**Second use.** Write $q=D/|c_z|^2$, $\gamma=-(1+z)/(1+\bar z)$, and put
$$
 Mv=T_z v+\gamma\left(\langle g,v\rangle-\frac{D}{c_z}\langle k_z,v\rangle\right)g .
$$
Now $Mh_w=\phi_z(w)h_w$ and $Mg=\gamma g$, by substitution. Cauchy–Schwarz and (2) give $\|M\|^2\le1+q$. Take $X=f$ and $Y=g-\langle f,g\rangle f$. Since $T_z f$ is perpendicular to both $g$ and $f$, (4) gives
$$
             \frac{s}{1+q}\left|A-\frac{D}{c_z}\ell\right|^2\le 2r .
 \tag{6}
$$
The exact metric identity
$$
        d(f,h_z)^2=E+\frac{1}{1+q}\left|A-\frac{D}{c_z}\ell\right|^2
$$
follows by expanding $\langle h_z,f\rangle=A+\bar c_z\ell$ and $\|h_z\|^2=1+1/q$. A naive sum gives $s d(f,h_z)^2\le4r$. Both estimates use the *same* residual, so the cost can be charged just once.

**Joint test.** Set $t=(1+q)^{-1/2}$ and let $W$ act by $t$ on $g$ and by one on its orthogonal complement. Both $W$ and $WM$ are contractions. Indeed for any vector $v$, the squared norm of the ground component of $WMv$ is bounded by $|\langle g,v\rangle|^2+D|\langle k_z,v\rangle|^2$ by Cauchy–Schwarz. Use (2) on the rest. Now
$$
      WM\otimes W-W\otimes WM
$$
has norm at most two and kills every accepted vector since each generating ray is an eigenray of $M$. Put $U=Wf$, $V=WMf$. Applying this operator to the residual gives $V\otimes U-U\otimes V$, so
$$
         \|V\|^2\|U\|^2-|\langle U,V\rangle|^2\le2r.
$$
Equation (3) makes the left side exactly $s d(f,h_z)^2+t^2 |A|^2 E$. This proves the stronger estimate in the table. Lean uses an equivalent test against elementary tensors, with the decrease of squared norm under attenuation proved directly. We can also choose the ground, whose squared distance is $s$. Taking the better of these choices proves the fourth-root guarantee including $s=0$.

## 4. Calibration and the failures at the endpoints

Write the recovered normalized ray as $f_{b,t}$, using (1). The desired line has ground probability $a$. We can keep precisely the same $t$. From (1),
$$
  d(f_{a,t},f_{b,t})^2=\frac{(a-b)^2(1-ab)}{(a+b-2ab)^2}.
 \tag{7}
$$
For any two unit vectors with respective ground probabilities $a,b$ and mutual distance $d_0$,
$$
     (a-b)^2\le d_0^2\min(1,2(a+b-2ab)).
$$
Indeed their overlap is at most $\sqrt{ab}+\sqrt{(1-a)(1-b)}$. Squaring and subtracting from one bounds the square of $\sqrt{a(1-b)}-\sqrt{b(1-a)}$. The corresponding sum is at most one and its square at most $2(a+b-2ab)$. Since $a+b-2ab\ge a(1-ab)$, (7) shows the cost of recalibration is at most $\sqrt{2/a}\,d(f,f_{b,t})$. Use the triangle inequality and section 3.

**The fourth root cannot be replaced by any larger exponent.** Fix $0<s\le1/2$, $a=1-s$. Write $f_{a,0}=\sqrt a(g+v)$ and test $x=\sqrt a(g-v)$. The ground has distance $\sqrt s$ exactly. For any other passing ray $g+w$ the continuous parts have $\operatorname{Re}\langle w,v\rangle>0$ by (1). Hence
$$
    |1-\langle w,v\rangle|^2 \le 1+\|w\|^2\|v\|^2\le 1+\|w\|^2 .
$$
This proves every passing ray is at least $\sqrt s$ away. Yet the accepted vector $2a\,g\otimes g-f_{a,0}\otimes f_{a,0}$ differs from $x\otimes x$ by $2a\,v\otimes v$, of squared norm $4s^2$. The actual projection can only do better. In particular there is no sensitivity linear in the vector error arbitrarily near the ground.

**The calibrated exponent cannot exceed one half.** At fixed $a\in(0,1)$ change the positive decay rate $a/(2(1-a))$ in $f_{a,0}$ by a factor $1+\eta$, renormalizing just its continuous part to norm $\sqrt{1-a}$. Its largest overlap with the fixed line is at $t=0$ by the triangle inequality for the integral. That overlap equals $a+(1-a)2\sqrt{1+\eta}/(2+\eta)$, so its distance is of order $|\eta|$. Its rejection probability is $O(\eta^2)$ by comparison with $f_{a,0}\otimes f_{a,0}$.

**Small ground weight has a different failure.** Keep the rate change fixed at a factor four and let $a\to0$. The largest overlap with the correct line tends to $4/5$. It is within $O(\sqrt a)$ in norm of an exact exponential reading on another line, since the adjusted ground probability there is $4a/(1+3a)$. Thus the calibrated constant must grow at least as fast as $1/\sqrt a$. At the other endpoint the sign-reversed examples force growth at least as fast as $1/\sqrt{1-a}$. The probability dependence obtained above has the correct orders at both ends.


## 5. From a state certificate to a time certificate

Suppose $a=1/2$ and the comparison is known. Two distinct statements about precision are useful.

1. **Access to the states on the calibrated line.** If a test vector is within $\eta$ of two possible readings at $t,u$, their distance is at most $2\eta$. From [the overlap formula](COMPARISON.md#2-the-model-and-why-the-recipe-works) their distance is $\sqrt3|t-u|/(2\sqrt{1+(t-u)^2})$. Hence the possible dates have diameter at most $4\eta/\sqrt{3-16\eta^2}$ when $4\eta<\sqrt3$. This estimate is independent of the date. It compares alternatives in one fixed frame.
2. **Access to the signed three-ray invariant alone.** Write $Z=4B(g,f_{1/2,t},f_{1/2,u})-1=1/(1+i\Delta)$, $\Delta=u-t$. If $|\widehat Z-Z|\le e$ and $e\sqrt{1+\Delta^2}<1$, inversion gives
$$
    |\operatorname{Im}(\widehat Z^{-1})-\Delta|
       \le\frac{e(1+\Delta^2)}{1-e\sqrt{1+\Delta^2}} .
$$
For ray errors $\eta_g,\eta_t,\eta_u$ one may take $e=4(\eta_g+\eta_t+\eta_u)$ plus direct estimation error in $Z$. Indeed $B$ is the trace of three ray projections in order. Change one at a time, using the operator norm of each difference and trace norm at most one for the product of the other two. This scalar inversion loses precision for long intervals. $Z$ approaches zero from both ends of the line. Nearby comparisons can instead be chained if intermediate readings are available.

Both statements give error in the model's time unit. No absolute origin or conversion to seconds follows. For actual repeated trials a simple example is zero rejections in $N$ independent comparisons with the same rejection probability $r$. The probability of that observation is $(1-r)^N$. At one-sided significance $\lambda$ one can exclude $r>1-\lambda^{1/N}$ in that case. This does not pay for estimating the ground probability, guaranteeing independent preparations or measuring the complex invariant.

## 6. Robustness beyond the pure model

**Imperfectly known ground probability.** If the observed ray has ground probability within $b$ of $1/2$ with $0\le b<1/2$, section 3 gives a passing ray at distance at most $\eta=\sqrt{2r/(1/2-b)}$. Its ground probability differs from $1/2$ by at most $b+\eta$. Equation (7) at $a=1/2$ gives a date on the designated line within $3\eta+2b$ of the tested state. This is useful for [perturbations of the comparison itself](OPERATOR.md).

**Two independent copies of a density operator.** If $\rho$ is mixed, $R$ is below the projection onto the symmetric subspace. Thus $r\ge(1-\operatorname{Tr}\rho^2)/2$ by the swap identity. Let $\lambda$ be the largest eigenvalue and $x$ an associated unit vector. Then $\lambda\ge\operatorname{Tr}\rho^2\ge 1-2r$. The trace distance to $x$ is $1-\lambda$. Positivity of the other terms in the spectral mixture gives $r_x\le r/\lambda^2$ for $x\otimes x$. All the estimates above now apply to $x$ and one may add $1-\lambda$ in trace distance and ground probability. For example if $\operatorname{Tr}\rho P_g=1/2$ and $r<1/4$, the resulting bound on distance to some balanced pure reading is
$$
     6r+\frac{3\sqrt{2r}}{(1-2r)\sqrt{1/2-2r}}.
$$
If the two inputs can be correlated the conclusion fails. A classical mixture of $f_{a,t}^{\otimes 2}$ at different dates always passes and can have a highly mixed marginal.

**Other densities.** Replace Lebesgue measure on the half-line by $w(x)dx$ with fixed $0<m\le w\le M$. The one- and two-copy norms are equivalent to the original ones with constants depending only on $m,M$. The closed passing span as a set of functions is unchanged. For example put $l=\min(1,m)$, $L=\max(1,M)$. If the new norm of $f$ is one, the old norm is in $[1/\sqrt L,1/\sqrt l]$. After old normalization the old rejection amplitude is at most $L/l$ times the new one. The old excited probability is at least $l/L$ times the new one. Normalized distance to each ray is the norm of a best scalar residual divided by the input norm, so its change is bounded by a factor $\sqrt{L/l}$. Hence the uncalibrated exponents persist. For any fixed ground probability in $(0,1)$, the derivative of $\int e^{-2cx}w(x)dx$ is finite and strictly negative at the required $c>0$. The local inverse and the norm derivative of the exponential family are bounded there, so calibration again has a linear cost in the rejection amplitude. Far from the line the trivial upper bound one suffices. These constants may deteriorate for a sequence of densities or shrinking spectral intervals.

## 7. Proof and prior art boundaries

* On the half-line **without the atom**, the square projection is equivalent to the Hardy to Bergman inequality for the square of an analytic function. To see this, transform the continuous kernel to disk coordinates. In the orthonormal monomials the accepted space is spanned by the normalized sums $e_i\otimes e_j$ on each $i+j=n$. If $F(\zeta)=\sum c_i\zeta^i$ has Hardy norm one, acceptance is $\sum_{n\ge0}|\sum_{i+j=n}c_i c_j|^2/(n+1)=\int_{\mathbb D}|F|^4\,dA/\pi$. Maximization at reproducing kernels is classical. See [Kulikov](https://arxiv.org/abs/2203.12349) [C308-2] and [Frank](https://arxiv.org/abs/2210.14798) [C299-7]. [Melentijević, section 3.4](https://arxiv.org/pdf/2508.01939#page=12) [C292-3] already gives quantitative Hardy stability for the increasing convex functional $G(t)=t^2$. The atom-free exponent is prior art. Related stability in other coherent-state models includes [Frank, Nicola and Tilli](https://arxiv.org/abs/2307.14089) [C299-4].
* The proof here also gives an elementary centered estimate without the atom. With $\|u\|=1$ and (3), $1-D|\langle k_z,u\rangle|^2\le2r$. For the first excited monomial $\zeta$ at $z=0$ the acceptance is $1/3$ (three splits of degree two) and the left side is one. The factor two is sharp in the limit for **this centering**. Take coefficients $c_{2j}=\sqrt{1-\rho}\,\rho^{j/2}$, $c_{2j+1}=0$, $0<\rho<1$. The backward shift has zero expectation at $z=0$ by parity. Then $E=\rho$, while acceptance is $(1-\rho)^2\sum_{j\ge0}(j+1)^2\rho^j/(2j+1)\ge 1/2$. Thus $E/r\ge 2\rho$, tending to two by the bound. The best constant after optimization over all fits is a different question. Conformal centering has a long history. See [Laugesen on Hersch and Szegő](https://arxiv.org/abs/2006.12531) and [Jaćimović and Kalaj](https://arxiv.org/abs/2410.02257) [C306-1].
* The claim to investigate here is the combination of an atom, its fixed phase and amplitude relative to the continuum, calibration, and the **change of exponent** for the clock comparison. The independently drawn copies, known subspace and tested input differ from the privacy objective in [Svozil](https://www.mdpi.com/1099-4300/28/3/307) [C310-1] or the proper-time-history witness in [Zeng et al.](https://arxiv.org/abs/2606.12755) [C310-4]. I found no proof of these particular joint estimates in the search. Priority remains open.
* Lean starts at the kernel hypotheses in [ClockKernel](ModularTime/ClockKernel.lean) and the two-copy Gram law in [TwoCopies](ModularTime/TwoCopies.lean). The accepted set is a closed span. The kernel equations, span identification with the coordinate realization, existence of the orthogonal projection and the measurement interpretation are used in writing here. Lean checks the **entire estimate** for those abstract data through [`Frame.stable_exp` and `Frame.stable_all`](ModularTime/PassingStability.lean), [`Frame.stabilized` and `Frame.balanced_line`](ModularTime/ReadingStability.lean) and the sharp obstruction [`Frame.reversal_witness`](ModularTime/GroundInstability.lean) in `ModularTime.Comparison.Noise`. These include the topological step [DiscZero](ModularTime/DiscZero.lean), [Centering](ModularTime/Centering.lean), the adjoint test [CopiesBound](ModularTime/CopiesBound.lean), the two errors [ShapeError](ModularTime/ShapeError.lean), [PhaseError](ModularTime/PhaseError.lean), the improved joint test [AreaTest](ModularTime/AreaTest.lean) and [WeightedShape](ModularTime/WeightedShape.lean), and [DistanceScale](ModularTime/DistanceScale.lean). The other endpoint examples, the calibrated sharpness examples, and sections 5–6 are written arguments.

