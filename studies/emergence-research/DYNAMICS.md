# What accuracy in one comparison buys in real time

Take the binary measurement on two copies from [the reconstruction](COMPARISON.md). Suppose the measured and true comparisons both belong to its unitary orbit. Their operator norm difference is at most $\eta$. We know neither the unitary relating the two presentations nor a common eigenbasis. How much can their predictions differ at the same signed duration $t$?

**Candidate theorem.** For every fixed $t\ne0$, moment order $p>0$ and budget $E>0$, the worst trace distance on inputs of true energy moment at most $E$ is
$$
        \boxed{\qquad \Theta_{t,p,E}\big(\eta^{\min(1,p/2)}\big)
                    \qquad(\eta\downarrow0).\qquad}
 \tag{1}
$$
A separate reference system of any size is allowed on input and output. A bound on **mean** energy gives square-root accuracy. A bound on the **second moment** gives linear accuracy. With no energy restriction there are pairs at arbitrarily small positive comparison distance for which the supremum trace distance is one.

The central estimate is **linear in the measurement error**, with only one power of energy on the input side. In the coordinates of [the operator classification](OPERATOR.md), let
$$
      R_V=(V\otimes V)R(V\otimes V)^*,\quad H'=VHV^*,\quad
      U_t=e^{-itH},\quad U'_t=VU_tV^*.
$$
Here $V$ is an arbitrary complex-linear unitary. In the units fixed by the model there is a numerical constant $C$ with
$$
     \boxed{\qquad
      \|(U'_t-U_t)(2+H)^{-1}\|\le C(1+|t|)\|R_V-R\|.\qquad}
 \tag{2}
$$
The bound is uniform in $V$ and $t$. The constant in (2) and its short-time behavior are not asserted optimal. Equations (1)–(2) are statements about the stability of the model. They do not give a protocol to estimate an infinite-dimensional measurement in operator norm.

For the sharp change in accuracy when one tests only product inputs, see [the restricted probe calculation](PROBES.md). For unknown finite spacings, see [section 11](#11-finite-clocks-with-unknown-scale).

## 1. Why the resolvent alone does not answer the question

On $\mathbb Cg\oplus L^2(0,\infty)$ take $H=0\oplus M_x$. The comparison gives the ground projection and $(2+H)^{-1}$ with linear norm error by [equations (3)–(4)](OPERATOR.md#2-identifying-the-ground-with-a-linear-error-bound). Alone, this resolvent estimate loses a power of energy. For example, at fixed $t\ne0$ exchange two narrow equal-width intervals centered at $B$ and $B+\pi/|t|$. The resolvent changes by $O_t(B^{-2})$, but the dynamics differ by two on either interval. Even with the input weight in (2), the difference is of order $B^{-1}$. A proof that only used resolvent error in place of comparison error would fail.

We use the rest of the measurement. A vector of energy $x$ lifts to all its two-part splits. The errors from the two parts can be estimated **together**, and most splits are into lower energies. This permits an estimate on a finite interval with a constant independent of its upper endpoint.

## 2. Fixing the ground and controlling low energies

Set $\eta=\|R_V-R\|$. First adjust the scalar phase of $V$ so that $\langle g,Vg\rangle\ge0$. The rotation $W$ through the smaller angle in the plane of $Vg,g$ taking $Vg$ to $g$, and acting identically on the orthogonal complement, satisfies
$$
     \|W-I\|=\sqrt{2-2|\langle g,Vg\rangle|}
                \le\sqrt2\,\|P_{Vg}-P_g\|\le\sqrt2\,\eta.
$$
Use the identity when the rays agree. Replacing $V$ by $WV$ changes $U'_t$ by at most $2\|W-I\|$ and $R_V$ by at most $4\|W-I\|$. It is enough to prove (2) assuming $Vg=g$. Write $\delta$ for the comparison error in this case.

Put $M=U_t^*VU_tV^*$, $D=M-I$, and $A=2+H$. Thus $Mg=g$, $U'_t-U_t=U_t D$, and $D$ is normal. The simultaneous translations commute with $R$. By the product rule for commutators and invariance of operator norm,
$$
        \kappa=\|[M\otimes M,R]\|\le2\delta .
 \tag{3}
$$
For $P=1_{H\le4}$ and $Q=1_{H\le5}$ the low-energy bound is
$$
       \|P D\|=\|D P\|\le C_0(1+|t|)\delta.
 \tag{4}
$$
Indeed $\|[V,A^{-1}]\|\le4\delta$ by the resolvent estimate (we round up). The low-to-low block $P[H,V]Q$, defined by the bounded cutoffs on both sides, equals $P A[V,A^{-1}] A Q$. Its norm is at most $168\delta$. Integrate the derivative of $P U_{t-r} V U_r Q$ to obtain $\|P[V,U_t]Q\|\le168 |t|\delta$. Also
$$
       \tfrac16\|P V(I-Q)\|
       \le\|P A^{-1}V(I-Q)\|
       \le4\delta+\tfrac17\|P V(I-Q)\|.
$$
The corresponding block of $[V,U_t]$ has norm at most $336\delta$. Since $PD=P U_t^*[V,U_t]V^*$ and $D$ is normal this proves (4), for example with $C_0=336$.

## 3. Two consequences of an almost invariant comparison

Let $S$ be the isometry into the accepted subspace,
$$
       (S v)(x,y)=\frac{v(x+y)}{\sqrt{2+x+y}}\quad(x+y>0),
         \qquad (S v)(0,0)=v(0).
$$
Here the measure on each variable is $\delta_0+dx$ on the nonnegative axis. Thus $R=SS^*$. The ground leg and the compressed unitary are
$$
  L=(\langle g|\otimes I)S=P_g\oplus M_{1/\sqrt{2+x}},\qquad
  G=S^*(M\otimes M)S .
$$
In this direct sum $P_g$ denotes the identity on the ground summand. In particular $G$ is contractive and fixes $g$. Multiply $(I-R)(M\otimes M)S$ on the left by $\langle g|\otimes I$. Repeat with $M^*$ and take adjoints. This gives two different estimates
$$
          \|M L-L G\|\le\kappa,\qquad \|L M-G L\|\le\kappa .
 \tag{5}
$$
They control the error $F=M-G$ through $\|L F+F L\|\le2\kappa$. For vectors in the domain of $L^{-1/2}$,
$$
   |\langle u,Fv\rangle|\le\kappa\|L^{-1/2}u\|\|L^{-1/2}v\|.
 \tag{6}
$$
To see this, integrate the negative derivative of $\langle e^{-rL}u,F e^{-rL}v\rangle$ from zero to infinity. The limit vanishes since $L$ has zero kernel. Cauchy–Schwarz applies since $\int_0^\infty\|e^{-rL}u\|^2 dr=\|L^{-1/2}u\|^2/2$ by the spectral formula and nonnegative integration.

An alternative proof of (6) useful for formalization replaces the integral by a discrete telescoping sum. Put $J=(I+L)^{-1}$ and $T=(I-L)J$. For $u,v$ of bounded energy support,
$$
   \langle u,Fv\rangle-\langle Tu,F Tv\rangle=2\langle Ju,(LF+FL)Jv\rangle,\qquad
   \|L^{-1/2}u\|^2-\|L^{-1/2}Tu\|^2=4\|Ju\|^2 .
$$
The sum of $\|JT^n u\|^2$ is finite, so $T^n u\to0$ since $\|x\|\le2\|Jx\|$. Sum the first identity and apply Cauchy–Schwarz. Approximation by bounded energy supports gives the full form estimate.

The other consequence is a recursion. Define
$$
         \Phi(X)=S^*(X\otimes M+I\otimes X)S .
$$
Since $D\otimes M+I\otimes D=M\otimes M-I\otimes I$,
$$
                  D=\Phi(D)+F,\qquad \|\Phi\|\le2 .
 \tag{7}
$$
The factor two in isolation is too large to iterate. The distribution of the two energies is important.

## 4. Controlling all energies without losing a logarithm

Put $D_>=(I-P)D(I-P)$ and $F_>=D_>-\Phi(D_>)$. Then $\|D-D_>\|\le2C_0(1+|t|)\delta$ by (4), and $\|F_>-F\|\le3\|D-D_>\|$. On any interval $(4,B]$ the form of $F_>$ therefore obeys
$$
        |\langle u,F_> v\rangle|\le K\|A^{1/4}u\|\|A^{1/4}v\|,
        \qquad K=(2+6C_0)(1+|t|)\delta,
 \tag{8}
$$
using (6) and $L^{-1/2}=A^{1/4}$ on the excited subspace.

Take the weight $w(x)=x-\sqrt x$ for $x>4$, zero elsewhere. A direct integral gives the following multiplication operator and **positive difference**, for $x>4$.
$$
 \begin{aligned}
  \Psi(w)&=S^*(w(H)\otimes I+I\otimes w(H))S,\\
  \Psi(w)(x)&=\frac{2w(x)+2\int_4^x w(y)\,dy}{2+x},\\
  w(x)-\Psi(w)(x)&=\frac{x^{3/2}/3+16/3}{2+x}
                     \ge \tfrac16\sqrt{2+x}.
 \end{aligned}
 \tag{9}
$$
In the last line use $x/(2+x)\ge2/3$ and $(2/3)^{3/2}\ge1/2$. The subtracted square root pays for (8). A linear weight alone has too small a difference.

Let $a_B$ be the norm of the compression of $w^{-1/2}D_> w^{-1/2}$ to $(4,B]$. It is finite since $w$ is bounded below by two there. For $u,v$ supported in this interval, $S u,S v$ have both coordinates at most $B$. In each occurrence of $D_>$ in (7) we can compress to this interval in its coordinate. The other tensor factor is a contraction. Factor $D_>$ between two square roots of the weight, and use Cauchy–Schwarz first on each term, then on their sum. The result is
$$
       |\langle u,\Phi(D_>)v\rangle|
           \le a_B\|\sqrt{\Psi(w)}\,u\|\|\sqrt{\Psi(w)}\,v\|.
$$
For example the first term uses only $\|(\sqrt w\otimes I)S u\|$ and the corresponding norm for $v$ besides $a_B$. It needs no assumption that $M$ preserves an energy interval.

Combining with (8) by the same two-term inequality bounds $|\langle u,D_> v\rangle|$ by $\|\sqrt Z u\|\|\sqrt Z v\|$, with
$$
            Z=a_B\Psi(w)+K\sqrt A.
$$
If $a_B>6K$, (9) gives $Z\le a_B w-(a_B/6-K)\sqrt A$. On this **finite** interval $\sqrt{2+x}/w(x)$ is bounded below by a positive number. Thus $Z\le (a_B-\epsilon_B)w$ for some $\epsilon_B>0$, contradicting the definition of $a_B$. We have proved $a_B\le6K$ with no dependence on $B$. Let $B\to\infty$ using density of bounded-support vectors and $w\le A$, then restore the low part. This proves
$$
                \|A^{-1/2}D A^{-1/2}\|\le7K.
 \tag{10}
$$
There is already a mean-energy estimate. Since $D=M-I$ for unitary $M$, $\|Dv\|^2=-2\operatorname{Re}\langle v,Dv\rangle$. Equation (10) bounds this by $14K\langle A\rangle_v$ in quadratic-form notation.

## 5. Moving both half powers to the input

The same ground leg that gave the error term also controls the change from a two-sided estimate to an input estimate. This step does not require any spectral partitions. On the full space, $L A^{1/2}$ has norm $\sqrt 2$ and equals the identity on the excited subspace. Both $D$ and $D^*$ kill the ground, so (10) implies $\|L D L\|\le7K$. Also $\|L F L\|\le\kappa$ by (6) since $L$ is a positive contraction. The exact identity
$$
          D L^2=L D L+(M L-L G)L-L F L
$$
now gives $\|D A^{-1}\|=\|D L^2\|\le7K+2\kappa$ by (5). Undo the ground rotation to prove (2). For example $C=100\,000$ suffices, using $(7(2+6\cdot336)+4)(1+4\sqrt2)+\sqrt2<100\,000$. Only the scaling of this bound is of interest here.

## 6. State predictions, including external references

For a density operator $\rho$ on the system and a reference, the moment condition is $\operatorname{Tr} \rho(H^p\otimes I)\le E$ in the spectral sense. Trace distance means half the trace norm. We compare the channels induced by $U_t$ and $U'_t$ on the first factor, with the identity on the reference. Purify the input, letting $v$ denote the purification. Tensoring a bounded operator by an identity preserves its norm. The output trace distance is bounded by the norm of the vector difference on the purification, by the pure-state formula and contractivity under partial trace. Also $\|A^{p/2}v\|\le C_p\sqrt{1+E}$, suppressing identities.

Let $\lambda=C(1+|t|)\eta$. For $0<\lambda\le1$ and $0<p\le2$ split at $A=\lambda^{-1}$. On the low part apply (2), on the high part the trivial bound two. This gives
$$
       \|(U'_t-U_t)v\|\le
       \big[\lambda(\lambda^{-1})^{1-p/2}
                    +2(\lambda^{-1})^{-p/2}\big]\,\|A^{p/2}v\|.
$$
For $p>2$, (2) gives the linear estimate directly. At zero error use (2) on a dense domain. In particular the upper bound in (1) is uniform on any compact set of times, and a sufficient condition for convergence even on growing time intervals is $\eta(1+|t|)\to0$.

## 7. Matching lower bounds

Use [the exact dilation formula](OPERATOR.md#change-of-rate) with
$$
         c=\left(\frac{1+\eta}{1-\eta}\right)^2,\qquad
         U'_t=e^{-itcH},\qquad c-1=\frac{4\eta}{(1-\eta)^2}.
$$
The two comparisons are exactly $\eta$ apart. Take input $\sqrt{1-w}\,g+\sqrt w\,v_B$ where $v_B$ is the normalized indicator of $[B,B+1]$ and $w=\min(1/2,E/(B+1)^p)$. Its moment is admissible. With $d=(c-1)t$ the squared trace distance is
$$
       1-|1-w+w z|^2
          =2w(1-w)(1-\operatorname{Re} z)+w^2(1-|z|^2),
        \qquad z=\int_B^{B+1}e^{-idx}\,dx .
 \tag{11}
$$
* For $p\le2$ use $B=\pi/|d|$. Then $z\to-1$ and $w$ is of order $|d|^p$. This proves the lower exponent $p/2$.
* For $p\ge2$ use $B=1$ fixed. The weight is fixed and positive, and $1-\operatorname{Re} z$ is of order $d^2$ by the cosine expansion. This proves the linear lower bound.
* With no budget take equal weights and shrink the interval around $\pi/|d|$. This gives supremum distance one at every $\eta\in(0,1)$ and $t\ne0$.

The example with a growing center also works for $|t|\ge1$ and $\eta|t|\to0$. Thus on long times the upper rate with $1+|t|$ is sharp up to constants depending on $p,E$. If instead $\eta|t|$ stays bounded away from zero one can use a smaller allowed dilation whose $|d|$ is fixed and nonzero. Uniform worst-case prediction then fails to converge. In particular the largest observation horizons permitting vanishing worst-case error are exactly those with $T(\eta)=o(1/\eta)$.

## 8. Relation to earlier work

The state metric and passage from operator estimates to channel bounds use existing energy-constrained methods. See [Shirokov](https://arxiv.org/abs/1706.00361) [C318-7], [Shirokov and Holevo](https://arxiv.org/abs/1812.07447) [C318-12], [Becker, Datta, Lami and Rouzé](https://arxiv.org/abs/2006.06659) [C318-2] and [van Luijk](https://arxiv.org/abs/2405.10259) [C318-1]. The distinction here is the **input** to (2). It is the norm error of a static yes/no projection on two copies. There is no assumed small perturbation of a Hamiltonian on its domain, common spectral basis, preservation of the energy budget by the rival or common energy cutoff on the outputs. The recursion (7) and weight (9) use the distribution of splits specific to this projection. I did not find (2) for this inverse problem in the searched literature. The exponent after (2) is a cutoff argument, and the lower examples are ordinary phase discrimination. Independent checking of the inverse estimate and its priority is warranted.

## 9. Uniform finite approximation

Take two unitarily related [finite comparisons](FINITE-CLOCK.md) with the same $N,h$, where $h\le1/4096$ and $Nh\ge1$. Set $H_{jj}=jh$. Then (2) holds with another **absolute** constant, independent of both $h$ and $N$. A common rescaling $H_{jj}=j\delta$ with $\delta/h$ in a compact subinterval of $(0,\infty)$ only changes the constant. In particular this applies eventually to the approximating sequence in the finite construction.

Here are the details accounting for the top boundary and the lattice.

* Use [the finite ground estimate](ESTIMATOR.md#5-a-simpler-bound-between-two-ideal-presentations) in the rotation step. When $Vg=g$, $L^2=K_R(g)$ equals one at $g$ and $(2-h+H)^{-1}$ on the excited space. Use $A=2-h+H$. Since the ground projection commutes with $V$, the resolvent commutator bound follows directly from $\|VK_R(g)V^*-K_R(g)\|\le\delta$ with $\delta$ here denoting the adjusted comparison error. The gap $1/(6-h)-1/(7-h)$ is at least $1/42$, so (4) holds unchanged.
* Take $S$ with the columns for totals $0$ through $N$ only. $R$ has **more** columns above $N$. We still have $RS=S$ and $(\langle g|\otimes I)R=L S^*$ since none of the higher totals touch the ground. These are the identities needed for (5). In particular no leakage into totals above $N$ was assumed small separately. The compression $G$ and (7) still use only $S$.
* The split weight at $x=jh>4$ is
  $$
       \Psi_h(w)(x)=
         \frac{2w(x)+2h\sum_{i=1}^{j-1}w(ih)}{2+x-h}.
  $$
  The weight is nondecreasing. Its left sums up to $x$ are at most its integral. Thus the numerator of $w-\Psi_h(w)$ after multiplication by $2+x-h$ is at least $x^{3/2}/3+16/3-hx$. This is at least $(1/3-h/2)x^{3/2}$. Since $x/(2+x-h)\ge2/3$ and $(1/3-1/8192)(2/3)^{3/2}>1/6$, the gain in (9) is at least $\sqrt{2+x-h}/6$.

This proves the same input bound with $A^{-1}$. Passing to $(2+H)^{-1}$ only decreases it. All upper bounds in section 6 follow uniformly. The continuum dilation lower examples use the continuous spectrum. They do not prove matching worst-case rates at finite $N$.

## 10. Proof boundary

[LegGraph.lean](ModularTime/LegGraph.lean) proves `ModularTime.Comparison.Evolution.graph` in an arbitrary complex inner product space. It yields $\|D L^2\|\le8\kappa+19r$ with $r$ bounding $\|D-D_>\|$. [CayleyStep](ModularTime/CayleyStep.lean) and [CayleyBound](ModularTime/CayleyBound.lean) prove the weighted defect estimate from (5). [LiftTransference](ModularTime/LiftTransference.lean) and [SplitBarrier](ModularTime/SplitBarrier.lean) prove the transfer and uniform weighted bound. [SplitWeight](ModularTime/SplitWeight.lean) checks the continuum integral, its difference and gain in (9). The formal proof uses additive quadratic bounds $2|\langle u,Dv\rangle|\le a(q(u)+q(v))$ and a least admissible constant on each band. It proves the final norm conclusion by continuity from a dense family of pairs.

The interface explicitly requires the two leg inequalities, bounded-band identities for $J,T,L$, the cutoff errors and weight inequalities, and expansions of the split lift into matching one-copy matrix elements with the two cost sums. In the application, insert any orthonormal basis on the unused tensor coordinate, including $M^*$ on the left in the first term. Project both active coordinates to the upper interval. Parseval and the isometry give exactly those sums. The representation by spectral multipliers, passage from the actual projection to the interface, tensor and spectral calculus, ground rotation, low-band estimate, state/channel interpretation and matching physical examples are written arguments. Lean does not check an end-to-end claim about experimental clock data.

## 11. Finite clocks with unknown scale

A finite version of the sharp rate (1) holds if **both** the unitary and the spacing may be unknown, as in the original finite decoding problem. No common calibration or known ground is required. Take the supremum over $N$, $h,h'\le1/4096$ positive, $Nh,Nh'\ge2$, and unitaries $V$ with
$$
    \|(V\otimes V)R_{h'}(V\otimes V)^*-R_h\|\le\eta .
$$
Use either the energy step $h$ in both models with their own respective weights, or the step $\Delta=\Delta_N(h)$ fixed by balancing the ground weight,
$$
          h\sum_{j=1}^N e^{-j\Delta}=1 .
$$
The result (2) holds with an absolute constant under each convention. At fixed $t\ne0$, $p,E>0$, the worst-case trace distance has order $\eta^{\min(1,p/2)}$. This is a uniform family result. At a fixed dimension and ceiling much smaller errors can be possible.

**Reading the scale.** [Estimate (12)](ESTIMATOR.md#5-a-simpler-bound-between-two-ideal-presentations) yields $d(g,Vg)\le14\eta$ also at unequal weights. The positive operators $A_h=K_{R_h}(g)$ and $V A_{h'}V^*$ are within $15\eta$ by the triangle inequality for the two effects and the two pure states. Their ordered eigenvalues differ by at most $15\eta$ by the min-max principle. Let $k=\lfloor1/h\rfloor$. We have $1/2\le kh\le1$ and $k+1\le N$. For $\eta\le1/180$,
$$
       a=(2+kh)^{-1}\ge1/3,\quad
       a'=(2+kh')^{-1}\ge1/4,\qquad
       |h'/h-1|=\frac{|a'-a|}{aa' kh}\le360\eta .
 \tag{13}
$$
The same inverse formula gives an estimate on a single noisy effect from [an estimated ground](ESTIMATOR.md). For instance, for ordered eigenvalues of $K_{\widetilde R}(\widehat g)$ after the first one, choose any index $k+1$ whose measured value is in $[1/3, 2/5]$. For sufficiently fine spacing and small error such an index exists, since the ideal sequence runs from $1/2$ to near or below $1/4$ with increments at most $h/4$. Invert that value by $(1/a_{\rm measured}-2)/k$. The true $kh$ is bounded above and away from zero, so the relative error is $O(\eta+d(g,\widehat g))$.

**Changing the weights.** In the common basis the projections at totals $s>N$ agree, as do those at zero and one. On the others the sine of the angle between the normalized sum directions gives the exact formula
$$
  \|R_{h'}-R_h\|=
      \max_{2\le s\le N}
        \frac{\sqrt{2(s-1)}|\sqrt{h'}-\sqrt h|}
          {\sqrt{(2+(s-1)h)(2+(s-1)h')}}\le
          \frac{|\sqrt{h'/h}-1|}{\sqrt{h'/h}+1}.
 \tag{14}
$$
Use the same maximization as for the continuum dilation, now over a subset of sums. Thus the comparison error for $V$ at a *common* $h$ is at most $361\eta$ by (13). Apply section 9. To account for the remaining diagonal change in the generator, use $|e^{-ijh't}-e^{-ijht}|\le j|h'-h||t|$ **on the input side**. More explicitly, one may first change the true diagonal step from $h$ to $h'$ in the common basis, then conjugate by $V$ with both steps now $h'$. Apply section 9 at $h'$, and use $\|(2+H_{h'})(2+H_h)^{-1}\|\le1+360\eta$. This avoids a claim that $V$ preserves the energy of the input. When $\eta>1/180$ use the trivial bound two.

**Balanced calibration.** Uniformly in this range,
$$
       h/2<\Delta<h,\qquad
       \tfrac12<\frac{d\Delta}{dh}
           =\frac{1-e^{-N\Delta}}{e^\Delta-Nh e^{-N\Delta}}<4 .
 \tag{15}
$$
At $\Delta=h/2$ the defining sum times $h$ exceeds one since $h/(e^{h/2}-1)\ge2e^{-h/2}$ and $1-e^{-Nh/2}\ge1-e^{-1}$. At $\Delta=h$ even the infinite series is smaller than one. Differentiate $e^\Delta-1=h(1-e^{-N\Delta})$. Use $Nh e^{-N\Delta}\le2/e$ and $e^\Delta\le1+h$ to obtain (15). In particular $|\Delta'/\Delta-1|\le8|h'/h-1|$. The preceding argument now applies to the intrinsic step too.

**Sharpness.** Fix $h$ strictly inside the permitted range or let it tend to zero. Use $h'=(1+\eta)h$, $V=I$. Equation (14) gives an admissible pair for all sufficiently small $\eta$. Write $l,l'$ for the corresponding two steps under the chosen convention. Then $(l'-l)/l$ is between positive numerical multiples of $\eta$, uniformly in $N$ by (15). Choose $N$ so large that $Nh\ge 4+4\pi/(|t|\eta)$. For $p\le2$ pick $j$ nearest to $\pi/(|t|(l'-l))$. This level is available, its phase tends to an opposite sign and $jl$ has order $1/(|t|\eta)$. Use ground and level $j$ with excited weight $\min(1/2,E/(jl)^p)$. Equation (11) with $z=e^{-ijt(l'-l)}$ gives the claimed lower bound. For $p\ge2$ take $j=\lceil 1/h\rceil$ so $jl$ is bounded above and away from zero, giving the linear rate. The upper bound follows from (2) as in section 6.

The error estimates are for nominally identical tests on two copies. A norm guarantee on an effect is a much stronger experimental input than good agreement on a short list of product states. The dependence of these conclusions on the available input states is a separate question.

## 12. Numerical checks

[verification/dynamics.py](verification/dynamics.py) constructs all $2N+1$ columns of 36 finite projections through $N=32$. It checks the compression identities, gains where the high band is present, the form and graph estimates, and the finite spacing formula. It also checks [the ground estimates](ESTIMATOR.md) on perturbed comparisons, including convex mixtures, and monotonicity of six alternating steps in each case. Those small examples test intermediate identities. They are outside the very fine spacing hypothesis of the uniform guarantee.

For larger ladders the script evaluates the exact scalar expressions without forming the tensor matrices. At energy span two the coefficient on $\eta$ obtained by dividing (12) of the estimator note was about 2.1924 at $h=0.0002$ and 1.3434 at $h=2^{-24}$. In 72 lower-bound families using both choices of step and moments from $1/2$ to 8, fitting the last six logarithmic errors against the actual angle in (14) gave slopes within $0.00029$ of $\min(1,p/2)$. These checks are independent of the formal proof. They are not measurements of a physical device.

