# Can one clock keep making records?

[Study 26](README.md) · [One final reading](Distance.md) · [Finite tests](Sparse.md) · [An explicit clock](HalfLine.md)

An optimal clock built for one finish line really can do better than a clock that must work indefinitely. Even if we only care about an extremely sparse sequence of late records, **the leading probability is cut in half**. There is a single clock that attains the new constant. Under a visibility condition, success arbitrarily far away fixes the state at every earlier cut. No list of paths is supplied.

There is a physical price. The probability of seeing a record this late still decays exponentially at fixed energy ratio. The finding concerns a stationary distribution of possible observations. It does not say a particular observer moves through them.

## 1. What counts as late?

Use the normalization of [Distance](Distance.md), now on a real or complex Hilbert space of any dimension. The static Hamiltonian is bounded, nonnegative and its nonzero spectrum lies in $[\gamma,\Lambda]$, with $0<\gamma<\Lambda$. Set
$$
T=\frac{(\Lambda+\gamma)I-2H}{\Lambda-\gamma},\qquad
q=\frac{\sqrt\Lambda-\sqrt\gamma}{\sqrt\Lambda+\sqrt\gamma},\qquad
t=\frac{q+q^{-1}}2.
$$
Thus $0<q<1$. On the stationary space $P=WW^\dagger$ the operator $T$ equals $tI$, and on $Q=I-P$ it is a Hermitian contraction. $W$ is an isometry onto the whole stationary space. For a projection $A$ at the source, and a collection of detector projections $B_n$, require
$$
B_nT^j A=0 \quad(0\le j\le n).
$$
A graph distance of at least $n+1$ suffices. Powers express which coordinates couple in the law. They do not describe $n$ successive observations. Write $M=W^\dagger A W$ and $N_n=W^\dagger B_n W$. Neither the output detectors nor their compressions have to commute.

Take first $M=aI$, $0<a<1$, $C=(1-a)/a$ and a unit input $u$. Write $b_n=\|B_n W u\|^2$, $C_j(\cos\theta)=\cos(j\theta)$ and $c_j=C_j(t)=(q^{-j}+q^j)/2$. Then

| Experiment | Best guarantee or bound |
| --- | --- |
| Choose a different law for each distance | $b_n\le C/(C+c_n^2)\sim 4Cq^{2n}$, sharp at each distance |
| A single fixed law, even along arbitrary subsequences | $\displaystyle\limsup_{n\to\infty} q^{-2n}b_n\le 2C$ |
| One fixed law attaining the latter constant | $b_n^*=2(1-a)q^{2n}/[a+(2-a)q^{2n}]$ at every distance for complete tail detectors |

The law in the third row is [an explicit half-line](HalfLine.md). Its finite sections retain these probabilities up to their last site. It permits arbitrary quantum operations on the payload through unitary gates with auxiliary systems.

For example take $a=1/2$ and $\Lambda/\gamma=9$, so $q=1/2$. At distance 6 the best single target has probability $4096/(4096+1025^2)$, while the sustained design has probability $2/1027$. The ratio approaches two as distance increases.

**What makes the inference possible?** The law, source, energy calibration and input must stay fixed. An increasing sequence of finite experiments on freshly optimized worlds answers a different question. For an infinite-dimensional input the assertion is pointwise for a fixed input. It need not be uniform over a sequence of different input states.

## 2. One late input tests the others

It is useful to keep the whole stationary space. Take any stationary vector $w$ and put
$$
g_w=PAw,\qquad e_w=QAw,\qquad v_w=w-g_w .
$$
The input need not be normalized. In this notation the general bound is
$$
\limsup_n q^{-2n}\|B_n g_w\|^2\le 2\|e_w\|^2. \tag{1}
$$
If equality holds, **for every stationary $w'$ and every $j\ge0$**,
$$
\langle e_{w'}, C_j(T)e_w\rangle=q^j\langle e_{w'},e_w\rangle. \tag{2}
$$
This includes cross terms even when the other inputs have never reached a large late probability. For a complex space, take real inner products and repeat with $iw'$. The identity $\langle e_{w'},e_w\rangle=\langle g_{w'},v_w\rangle$ follows by expanding $A^2=A$.

For one vector with $e_w\ne0$, (2) determines its normalized excited spectral measure uniquely. The measure is the image under $x=\cos\theta$ of
$$
d\nu_q=\frac{1-q^2}{1-2q\cos\theta+q^2}\,\frac{d\theta}{\pi},\quad 0\le\theta\le\pi. \tag{3}
$$
Indeed the density relative to uniform angle is $1+2\sum_{j\ge1} q^j\cos(j\theta)$ by the geometric series. Polynomials in $x$ are dense in the continuous functions on this compact interval. No finite spectrum can satisfy (2) for a nonzero $e_w$.

There is important precedent. In the scalar problem the optimal detector is governed by the Christoffel function at an exterior point. [Benedikt Buchecker, Theorem 1.1 and Corollary 1.3](https://arxiv.org/pdf/2509.12445#page=3) give the corresponding scalar asymptotics on Jordan arcs and characterize the maximizing measure. [Len Bos](https://drna.padovauniversitypress.it/2021/3/4) identifies the limiting measure of degree-dependent optimal prediction designs on the interval. These results motivate distinguishing a fixed measure from a sequence of optimal ones. Below we give a direct Hilbert space argument, use all the inputs together and recover physical cuts. We make no priority claim.

## 3. Proof by two projections

The argument also quantifies the loss in (1). Realify the Hilbert spaces. Double the excited space, write $S=T|_Q$, $D=\sqrt{I-S^2}$, and define
$$
U=\begin{pmatrix}S&-D\\D&S\end{pmatrix},\quad J=\operatorname{diag}(I,-I),\quad
z_j(w)=U^j(e_w,0).
$$
Let $L$ read the first component. Then $JUJ=U^{-1}$ and $Lz_j(w)=C_j(T)e_w$. The rotation is a proof device. Its powers need not be physical dynamics. [RootSeries](formal/RootSeries.lean), [Defect](formal/Defect.lean), [TwoCopies](formal/TwoCopies.lean), [Excitation](formal/Excitation.lean) and [BandPort](formal/BandPort.lean) construct it in Lean starting from the Hermitian band. For the square root, start $X_0=0$, $X_{n+1}=(S^2+X_n^2)/2$. The difference in norm is bounded by the difference for the scalar iteration at $S=1$. The limit gives $D=I-X_\infty$. The implementation permits extra stationary copies, projecting them out at $L$.

For each input define $k_w$ to be the projection of $z_0(w)$ perpendicular to the closed span of
$$
z_j(w')-q^j z_0(w'),\qquad j\ge0,\quad w'\text{ stationary}.
$$
At finite degree $n$ the reflection $R_n=U^{2n}J$ sends $z_j$ to $z_{2n-j}$. Write $F_n=I+R_n$, $r_n=q^{2n}$ and $s_n(w)=F_n z_0(w)/(1+r_n)$. Let $\Pi_n$ project perpendicular to all
$$
F_n z_j(w')-(q^j+q^{2n-j})s_n(w'),\qquad 0\le j\le n.
$$
Put $y_n(w)=\Pi_n s_n(w)$. All projections use closed subspaces, including when there are infinitely many inputs.

The key identity and limit are
$$
q^n B_n L U^{-n}y_n(w)=-B_n g_w,\qquad
\lim_n\langle y_n(w),y_n(w')\rangle=2\langle k_w,k_{w'}\rangle. \tag{4}
$$

* For the first, $LU^{-n}F_n z_j=2C_{n-j}(T)e$. Separation gives $B_n C_{n-j}(T)e=-c_{n-j}B_n g$. Multiply by $2q^n$ and use $2q^n c_{n-j}=q^j+q^{2n-j}$. The map on the left kills every relation projected out at degree $n$.
* For the second, $\Pi_n F_n$ has norm at most two. Applied to any fixed generator $z_j-q^j z_0$ it equals $(q^{2n-j}-q^{2n+j})y_n$ for $n\ge j$ and tends to zero. Use the uniform bound to pass from the span to its closure. On the other hand $F_n k_w$ is already in the range of $\Pi_n$ by the defining inner products of $k_w$. Directly, $\langle F_n k_w,y_n(w')\rangle=2\langle k_w,k_{w'}\rangle$. Combining these facts with $\Pi_n F_n z_0=(1+r_n)y_n$ proves the limit. No assertion that the original spectral measure has a density enters the proof.

In particular the right side of (1) can be replaced by $2\|k_w\|^2$. If the limsup is at least $d$, then
$$
2\|z_0(w)-k_w\|^2\le2\|e_w\|^2-d .
$$
The error in (2) is at most $\|z_0(w)-k_w\|\|z_j(w')-q^j z_0(w')\|$. Equality in (1) proves (2). Conversely (2) gives $k_w=z_0(w)$ and $(1+r_n)\|y_n(w)\|^2=2\|e_w\|^2$ **exactly**. A detector can still discard some of the attainable probability.

[ReflectionPair](formal/ReflectionPair.lean), [Residual](formal/Residual.lean), [Fading](formal/Fading.lean), [PairedLimit](formal/PairedLimit.lean), [FarPort](formal/FarPort.lean) and [LateRecords](formal/LateRecords.lean) prove (4) and stability. [PersistentSource](formal/PersistentSource.lean) specializes them to $T,P,A,B_n$. An independent [averaged proof](formal/SustainedPrice.lean) tests two degrees together, subtracting $x^n$ to suppress band-edge atoms. It applies to the stated scalar variational inequalities for a probability measure.

## 4. Exact finite detector optimization

Write $G_n$ for the Gram operator of $u\mapsto y_n(Wu)$, $K$ for the Gram operator of $u\mapsto k_{Wu}$. The limit in (4) is weak operator convergence $G_n\to 2K$, and norm convergence for finite input dimension. Here $0\le K\le M-M^2$.

For a trial input $u$ and desired input $z$ we have
$$
\|B_n Wz\|^2\le \|z-Mu\|^2+q^{2n}\langle u,G_n u\rangle. \tag{5}
$$
Apply $B_n$ to $W(z-Mu)-q^n LU^{-n}y_n(Wu)$ and use (4). The two terms are orthogonal. The best detector for a source of range $\overline{\operatorname{ran} AW}$ projects onto the orthogonal complement of the span of $C_j(T) AWu$, $j\le n$, all inputs. At a minimizer of (5) the trial vector is already in this complement. Indeed $LU^{-n}$ is isometric on reflected vectors, and the defining relations give
$$
\langle LU^{-n}y_n(Wu), C_j(T)e_{Wu'}\rangle=q^n c_j\langle u,G_nu'\rangle.
$$
This leaves precisely the normal equation $(M^2+q^{2n}G_n)u=Mz$.

For $M$ boundedly invertible the optimal effect is therefore
$$
N_n^*=I-M(M^2+q^{2n}G_n)^{-1}M,\qquad
q^{-2n}N_n^*\longrightarrow 2M^{-1}KM^{-1}
$$
in finite input dimension. The order of the factors matters. If $A$ sees extra vectors outside the range used in (5), the same upper bound holds but the optimum can be smaller. For $M=aI$ and (2) on every input we get exactly $b_n^*I$ for the complete detector.

[PredictionCost](formal/PredictionCost.lean) proves the variational inequality and equality given the normal equation, the stated inner product preservation and detector completeness. [FullTail](formal/FullTail.lean) proves the single-input formula and its limit. The printed matrix inverse and the weak-to-norm statement in finite dimensions are deductions here. [Numerical checks](checks/sustained.py) compare the two constructions with noncommuting matrices.

## 5. Recovering early states from late success

Let $U_k$ be an orthogonal projection containing the range of $C_k(T)A$ with
$$
B_{k+n}T^j U_k=0\quad(0\le j\le n).
$$
For a graph, use the radius-$k$ ball. Assume **source coverage**. Every stationary component $P x$ is of the form $PAw'$ for some stationary $w'$. For finite input dimension this means $M$ has no zero eigenvalue.

If $w$ attains equality along even one subsequence in (1), then **every such cut** satisfies
$$
\boxed{\quad U_k(c_k g_w+q^k v_w)=C_k(T)Aw.\quad} \tag{6}
$$
For $g_w=aw$ and $\|w\|=1$, the stationary probability outside that cut is exactly $b_k^*$. This says more than a probability fit. For $M=aI$ and saturation on every input, the vector of stationary amplitudes in each ball is fixed. Taking successive differences gives orthogonal copies of the input, one per layer. They are nonzero by the [mass formula](HalfLine.md). Their span equals the cyclic subspace generated by $AW$ by the triangular Chebyshev recurrence. The law on this subspace is tridiagonal. Orthogonal unused modes may still be present.

**Proof.** Write $D_n=q^n v_w-C_n(T)e_w$. The reflection identity is
$$
2 C_n(T)D_{k+n}=D_k+D_{k+2n}.
$$
By (2), $\|D_n\|^2=q^{2n}\|v_w\|^2+(1+q^{2n})\|e_w\|^2/2$. Along the saturating subsequence the detector sees all this norm in the limit since $B_n D_n=q^n B_n v_w+c_n B_n g_w$. Also $D_j\rightharpoonup0$, first against the polynomial orbit of $e_w$ by (2) and the cosine product formula, then by density on its closed span.

For an early $x$ in the range of $U_k$, choose $w'$ with $g_{w'}=P x$. The test
$$
C_n(T)x-\frac{c_n}{c_{k+n}} C_{k+n}(T)Aw'
$$
is invisible at $B_{k+n}$ and uniformly bounded. Its stationary component cancels. The second term is orthogonal to $D_{k+n}$ by (2) and $C_j^2=(1+C_{2j})/2$. Hence the inner product of $C_n(T)x$ with $D_{k+n}$ tends to zero along the shifted subsequence. Reflection gives $\langle x,D_k\rangle=0$. Since $D_k=c_k g_w+q^k v_w-C_k(T)Aw$, this is (6).

[Signal](formal/Signal.lean), [WeakWave](formal/WeakWave.lean), [RecoveryLimit](formal/RecoveryLimit.lean), [CancelGround](formal/CancelGround.lean) and [EarlyRecovery](formal/EarlyRecovery.lean) prove these steps. [ClockRecovery](formal/ClockRecovery.lean) and [EarlierLaw](formal/EarlierLaw.lean) give the conclusion from physical projections. The [finite bound](Sparse.md) gives an independent quantitative route.

**A single invisible ground direction defeats (6).** Add an orthogonal stationary unit vector $d$ unseen by $A$ to the optimal single-input clock. Keep the source. From radius one onward add the same vector $w+d$ to every near subspace. The subspaces are still nested and applying $T$ increases the radius by at most one, because $w+d$ is stationary. With respect to the successive orthogonal differences this is still a nearest-layer law. If $y$ is the original far part of $w$ and $p=\|y\|^2$, the new one is $(y-pd)/(1+p)$, of squared norm $p/(1+p)$. All finite tail probabilities from radius one change, while $q^{-2n}b_n$ has exactly the same limit. [DarkGround](formal/DarkGround.lean) checks this projection and limit. The extra dimension breaks coverage, even though the chosen input itself has positive source weight.
