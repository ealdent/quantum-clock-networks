# A clock and a changing state from one question on two copies

**Candidate result.** Take a complex Hilbert space and one orthogonal projection on two identical copies. For the projection constructed here, that is enough to recover a distinguished stationary ray, a line of clock readings with signed durations, a positive generator of translations, and a changing two-dimensional conditional state. No input Hamiltonian, timing labels, clock split within one copy, time origin or given stationary vector is needed. Even after discarding the comparison and keeping only the unlabelled two-dimensional reading spaces, no nonlinear change of time or independent basis change at each date survives.

The information is in **which pairs the comparison accepts**. The model uses an atom and a continuous half-line and encodes addition by treating all splits of the same total alike. It is an inverse construction, with a substantial physical input. A single projection in infinite dimension can specify an enormous amount of information. This result does not explain why our universe would supply that relation, or establish an experienced passage of time.

[Noise in a prepared state](NOISE.md) · [Errors in the comparison](OPERATOR.md) · [Prediction accuracy](DYNAMICS.md) · [Which probes suffice](PROBES.md)

[Obstruction on one system](CHOICE.md) · [Finite realizations](FINITE-CLOCK.md) · [Other observer spaces](KRYLOV.md) · [Bounded energies](REALIZATION.md) · [Lean theorem guide](#8-checks-and-boundaries) · [Literature](#9-what-was-known)

## 1. The rule, without a choice of coordinates

Write $R$ for the one given projection on $\mathcal H\otimes\mathcal H$, with the same unitary acting on the two copies. The following procedure uses just linear algebra on them.

1. Keep the rays $[f]$ for which $R(f\otimes f)=f\otimes f$. Call these passing rays.
2. For each, form the subspace
   $$
   S_f=\{v:R(f\otimes v+v\otimes f)=f\otimes v+v\otimes f\}.
   \tag{1}
   $$
   It is the space of variations passing the test to first order. It always contains $f$. Find the unique passing ray $[g]$ with $\dim S_g=1$.
3. Keep as readings the passing rays with $|\langle g,f\rangle|^2=1/2$ for unit representatives. This equal-weight convention is explicit. Other fixed weights in $(0,1)$ give different resolutions. Put $P_f$ equal to the projection onto $S_f$.
4. Using the three-ray product
   $$
    B(g,f,k)=\langle g,f\rangle\langle f,k\rangle\langle k,g\rangle
   $$
   with the inner product linear in the second variable, assign the signed duration
   $$
    \boxed{\ \Delta(f,k)=\operatorname{Im}\frac{1}{4B(g,f,k)-1}.\ }
    \tag{2}
   $$
   All three unit vector phases cancel. The orientation is relative to complex linear quantum mechanics. Allowing antiunitaries also allows the opposite sign.

For this example the recipe succeeds. Each $S_f$ at a reading has dimension two. For **every** starting reading and **every** real interval there is exactly one endpoint. Durations add. Pairwise transition probabilities by themselves determine the absolute durations. Using the family of $P_f$ to compare the conditional states of $g$, the probability of being in the initially absent direction is
$$
 \boxed{\ p(\Delta)=\frac{3}{19}\sin^2\!\left(\frac{\sqrt{19}}3\Delta\right).\ }
 \tag{3}
$$
The readings never recur. The internal two-level probability is periodic. The distinction between these two statements matters.

## 2. The model and why the recipe works

Here is a coordinate model to specify $R$ and **prove** the decoding. Use
$$
 \mu=\delta_0+1_{x>0}\,dx,\qquad \mathcal H=L^2([0,\infty),\mu).
$$
Use the orthogonal projection onto functions of the sum in $L^2(\mu\otimes\mu)$,
$$
 \operatorname{ran}R=\{F(x+y):F\in L^2(\mu*\mu)\},\qquad
 \mu*\mu=\delta_0+(2+s)1_{s>0}\,ds .
 \tag{4}
$$
The pullback is isometric, hence its image closed. For $s=x+y>0$, the projected amplitude equals
$$
 \frac{\xi(0,s)+\xi(s,0)+\int_0^s \xi(x,s-x)\,dx}{2+s}.
$$
At $(0,0)$ it is unchanged. Fubini and the change of variables $(x,y)\mapsto(x,x+y)$ verify orthogonality. The construction gives one swap-symmetric binary question. The separate values of the sum, its spectral projections and the coordinates in (4) need not be supplied to the decoder. Of course the identification of the two copies is supplied. A two-copy test presupposes two systems with the same description. It does not duplicate arbitrary unknown states.

Write $f=(A,w)$ for the value at the atom and the half-line component. The two legs $(0,s)$ and $(s,0)$ force the passing condition to be
$$
 w(x)w(y)=A w(x+y)\quad\text{for a.e. positive }(x,y).
 \tag{5}
$$
Conversely this condition suffices, since the product is square integrable. With $w=0$ one gets the ray $g=(1,0)$. Otherwise $A\ne0$, and rescaling $A$ to one gives exactly
$$
 f_z=(1,e^{-zx}),\quad \operatorname{Re} z>0.
 \tag{6}
$$
Here and below writing a vector for its ray does not assert unit norm.

For clarity, the measurable version of this old functional equation needs no assumed smoothness. If $w(x)w(y)=F(x+y)$ a.e., compare $(x+h,y)$ and $(x,y+h)$ for each fixed $h\ge0$. This gives $w(x+h)=c(h)w(x)$ a.e. for each $h$. Pick a smooth test function supported in a compact subinterval of $(0,\infty)$ whose integral against $w$ is nonzero. Such a function exists since a locally integrable function that vanishes as a distribution vanishes a.e. Integrating the shift identity gives a smooth representative for $c$ as a ratio of convolutions. Thus $c(0)=1$, $c(h+k)=c(h)c(k)$, and $c(h)=e^{-zh}$ by differentiating at zero. Fubini now gives $w(x)c(y)=w(y)c(x)$ a.e. The multiplier in $w(x)=C e^{-zx}$ equals $A$ by (5). Square integrability forces $\operatorname{Re} z>0$. These steps are checked in Lean.

At $g$, equation (1) makes the half-line component of $v$ vanish a.e. since its value at $x+y$ must be zero for a.e. pair. At $f_z$, write $v=(B,u)$. Equation (1) now says that $e^{zx}u(x)-B$ is additive a.e. on the positive half-line. Testing against a compactly supported smooth function with nonzero integral gives a smooth representative. Continuity gives exact additivity there, hence linearity. Consequently
$$
 S_g=\mathbb Cg,\qquad
 S_{f_z}=\operatorname{span}\{f_z,\ (0,x e^{-zx})\}.
 \tag{7}
$$
The extra vector is square integrable and nonzero for every allowed $z$. This proves the claimed intrinsic identification of $g$.

With the equal-weight rule, $\int_0^\infty |e^{-zx}|^2dx=1$ and $\operatorname{Re}z=1/2$. Denote the resulting unit vectors by
$$
 u_t=(1,w_t)/\sqrt2,\qquad w_t(x)=e^{-x/2-itx},\qquad t\in\mathbb R .
$$
In this proof coordinate the inner product is
$$
 \langle u_s,u_t\rangle=\frac{1+(1+i(t-s))^{-1}}{2}.
$$
Hence $(4B(g,u_s,u_t)-1)^{-1}=1+i(t-s)$. This proves (2), including the full range and additivity. With $d=t-s$ the pair probability is $(4+d^2)/(4+4d^2)$, strictly decreasing in $|d|$. The atom-free case in section 7 shows why the extra leg is consequential.

## 3. Is the motion really fixed?

In this representation translations act by $U_s(A,w)=(A,e^{-isx}w)$. They preserve $R$ since the product phase depends only on $x+y$. They fix $g$ and take $u_t$ to $u_{t+s}$. Conversely any unitary preserving $R$ on simultaneous copies preserves the intrinsic steps above, and hence acts on the readings by a translation. After fixing its scalar by requiring it to fix $g$, it sends the actual $u_t$ to the actual $u_{t+s}$ since their inner product with $g$ is fixed and nonzero.

Their linear span is dense. Orthogonality to all $u_t$ says the Fourier transform of a finite complex measure, with one atom and an integrable density proportional to $e^{-x/2}\overline{w(x)}$, vanishes identically. Fourier uniqueness gives zero measure. The same argument on $\mu*\mu$ proves that the $u_t\otimes u_t$ span a dense subspace of $\operatorname{ran}R$. The reading rays even determine the original comparison.

Thus the whole projective unitary symmetry group of $R$ is one copy of the additive real line. Strong continuity follows by dominated convergence. Fixing $g$ as a vector gives the unique lift with that property. Its self-adjoint generator is multiplication by $x$ with its natural domain $\int x^2|w|^2<\infty$, ground energy zero, no ceiling. Other choices of common continuous phase compatible with a group add a scalar to the generator. There is no symmetry-selected origin, since translations act transitively. The arithmetical sign in (2) is conventional. With $U_s=e^{-isH}$ it gives the lower-bounded generator. Complex conjugation preserves $R$ and interchanges $t$ and $-t$.

This is compatible with [the one-copy obstruction](CHOICE.md). The new input commutes with $U_s\otimes U_s$. It does **not** commute with arbitrary identical nonlinear rephasings $e^{i\varphi(H)}\otimes e^{i\varphi(H)}$. The phase relation across the two copies supplies exactly the information those rephasings would have erased.

## 4. The measured change, including the comparison convention

The stationary ray is $g$. In the reading space $S_t$ put $f_t=(1,w_t)$, $v_t=(0,xw_t)$, and use the orthogonal basis $2f_t-v_t,v_t$, of squared norms 6 and 2 respectively. Let $V_t$ be its column map. Direct evaluation using $\int_0^\infty x^n e^{-x}dx=n!$ gives
$$
 V_t^*V_t=D=\begin{pmatrix}6&0\\0&2\end{pmatrix},
 \quad V_t^*g=\binom{2}{0},
 \quad D^{-1} V_t^*HV_t=h=\begin{pmatrix}1/3&-1/3\\-1&3\end{pmatrix}.
$$
The matrix $h$ is self-adjoint for the metric $D$. In the orthonormal basis its off-diagonal entries are both $-1/\sqrt3$. The single-reading yes probability is $2/3$ at every date, and $P_tg/\|P_tg\|=(2f_t-v_t)/\sqrt6$.

How to compare to the initial reading is essential. **Project successively back along the intermediate reading spaces.** Take a normalized conditional state at $t$ and project to $t-t/n$, then $t-2t/n$, down to 0. No Hamiltonian is used in these comparison steps. In the two displayed coordinates one step has matrix
$$
 K(d)=D^{-1}V_s^*V_{s+d}
  =\begin{pmatrix}
  (2+2z-2z^2+z^3)/3 & (z^2-z^3)/3\\
  z^2-z^3 & z^3
  \end{pmatrix},\qquad z=(1+id)^{-1}.
 \tag{8}
$$
This follows by integrating $x^n e^{-(1+id)x}$, giving $n!/(1+id)^{n+1}$. In particular $K(0)=I$, $K'(0)=-ih$. The product $K(t/n)^n$ tends in operator norm to $e^{-iht}$. One proof compares the step to the group element of the same slope. Both norms are at most $1+C|t|/n$ for large $n$, the single-step difference is $o(1/n)$, and a telescoping sum tends to zero. In Lean the comparison is made directly to the explicit group below. The same estimate with a sum of interval lengths works for arbitrary partitions of a fixed oriented segment as the mesh tends to zero.

In units of $1/\sqrt6$, the initial column at $t$ is $(1,0)^T$. At the end it becomes
$$
 \binom{X(t)}{Y(t)}
  = e^{-5it/3}
   \binom{\cos(\omega t)+\tfrac43 i\,\sin(\omega t)/\omega}
         {i\,\sin(\omega t)/\omega},
 \qquad \omega=\sqrt{19}/3.
$$
The other column of the comparison group is $(Y/3,X-8Y/3)^T$. Both columns follow from $(h-\tfrac53 I)^2=\tfrac{19}{9}I$. They also verify the composition rule and the differential equation directly. The weighted norm is $|X|^2+|Y|^2/3=1$. Hence the chance of passing **all** the comparison steps and finding the orthogonal direction $v_0/\sqrt2$ tends to $|Y|^2/3$, which is (3). The initial selection of the yes answer at $t$ was conditioned on. Multiply by $2/3$ if it too counts toward joint success. The first positive maximum occurs at $3\pi/(2\sqrt{19})$.

This is a relation among a stationary state, two endpoints, and intermediate questions. With the comparison transported by the group $U_t$ itself the conditional column is constant. Every *single-reading* measurement that transforms covariantly with the input data has constant statistics in $g$. The rotation in (3) uses the parallel comparison given by neighbouring projections. It is a nonconstant invariant of that path. This does not say that a laboratory has implemented the successive measurements without an external ordering resource, that a record of them has appeared, or that the parallel comparison is forced by all possible operational conventions.

## 5. Throw away even the original comparison

Give someone only the **bare set of two-dimensional projections** $\{P_t\}$. Can another account preserve how every question acts between spaces, yet describe a different time or motion?

Write $d(t)=\det K(t)=(1+2it/3)/(1+it)^4$. The determinant of the return map on the first plane and the determinant for a three-plane loop are basis-independent. Two facts suffice to recover the labels.

* $|d(t)|^2=(9+4t^2)/(9(1+t^2)^4)$ is strictly decreasing with $|t|$, down to zero. Hence any relabelling preserving all two-plane returns is a translation or reflection of the usual line. For instance, distances to 0 and 1 already pin the coordinate after matching these two anchors.
* The determinant for the loop with successive differences $1,1,-2$ is
  $$
   d(1)^2d(-2)=-19/90000-203i/33750.
  $$
  Reversal conjugates it, so even one oriented three-plane test excludes a reflection by complex-linear equivalence.

There is also rigidity inside the planes. Allow *any* invertible complex matrices $A_s$ with
$$
 A_s K(t-s)=K(F(t)-F(s)) A_t\quad\text{for every }s,t.
 \tag{9}
$$
The two determinant arguments apply by cancellation around loops. After the translation is removed, $A_0$ commutes with both
$$
 K(1)K(-1)=
 \begin{pmatrix}8/9&1/12+i/9\\1/4-i/3&1/6\end{pmatrix}
 \quad\text{and its conjugate}.
$$
Their simultaneous commutant consists of scalars by the four entry equations. Since $d(t)\ne0$ for every $t$, (9) forces every $A_t$ to be that same scalar. **No continuity, isometry or surjectivity hypothesis on $F$ is needed.** In particular any ambient complex-linear unitary carrying the set of projections into itself is $U_b$ up to a scalar, by the density above.

Thus a bare plane family generated in this manner fixes its translation group. In the single-copy representation the unique normalizable common stationary ray is again $g$, since the continuous part of multiplication by $x$ has no eigenvectors. One can identify the ray and normalize the lift without knowing (4). The numerical time unit in the formulas comes from our normalized kernel. A physical conversion to seconds would require separate calibration.

## 6. What is gained from using two copies?

The [one-system theorem](CHOICE.md) permits all stationary observables on the one copy, including extra data that do not commute with one another. With a supplied $H$ this still admits every phase function of $H$ as a symmetry. Any actual changing family selected from a countable list must repeat. Dropping $H$ as a supplied object cannot improve that bound for a putative symmetry $U_t$ of all those data. One can always add its generator before applying the bound. This proves a minimality statement **for that model of selection**. A single joint question is sufficient here. A channel, a chosen algebra preserved as a set, an order relation or a specified family of histories are different kinds of data.

There is no contradiction with the fact that $R$ is itself a stationary operator on a larger Hilbert space. The allowed basis changes there are required to act identically on the two factors, and the extracted clock is on a single copy. Forget the factorization and this argument fails. In particular $R$ as an abstract infinite projection with infinite corank carries no such information by itself.

## 7. How special is this example?

**Remove the atom.** For Lebesgue measure on the positive half-line the nonzero passing vectors are proportional to $e^{-zx}$, $\operatorname{Re}z>0$. Dilation $f(x)\mapsto\sqrt c\,f(cx)$ preserves the comparison, acts transitively on the positive widths, and changes the scale of translations. No single fixed-width line or normalizable stationary vector is distinguished in this way. The atom and the cross terms in (4) fix information lost by this reduction.

**Alter the density.** Replace $dx$ by $w(x)dx$ with $0<m\le w(x)\le M<\infty$ a.e. Equations (5)–(7) remain valid. There is a unique $a>0$ with $\int e^{-2ax}w(x)\,dx=1$ by continuity, strict decrease and the two endpoint limits. Thus the equal-weight rule still selects a line $z=a+it$, with positive generator and the same stationary ray. The overlap is now the Fourier transform of the damped density plus the atom. There is no reason to use the numerical rational formulas (2)–(3) for that model.

In fact the line still has a fixed rate even for a highly irregular $w$. A unitary preserving the comparison fixes $g$ up to phase, then acts on the equal-weight vectors by a bijection $F$ preserving their inner products. This is an isometry of a homogeneous metric line. The [ruler theorem](RULER.md) implies $F(t)=b+ct$ with $c\ne0$, since the orbit is injective by absolute continuity. Preservation of the complex overlaps then gives equality of the damped probability law and its rescaling by $c$. Its strictly positive finite mean forces $c=1$. Fourier uniqueness still gives density of the linear span. Arbitrary bounded positive changes of weight therefore leave exactly the same projective symmetry group. Internal change persists too. In the basis of (7) the Gram and energy forms are
$$
 G=\begin{pmatrix}2&m_1\\m_1&m_2\end{pmatrix},\qquad
 J=\begin{pmatrix}m_1&m_2\\m_2&m_3\end{pmatrix},
 \quad m_k=\int x^k e^{-2ax} w(x)\,dx .
$$
The projected state is along $f_z-(m_1/m_2)v_z$. Its energy matrix element against the orthogonal direction $v_z$ is $m_2-m_1m_3/m_2<0$ by strict Cauchy–Schwarz. Thus the compression actually moves it. This robustness concerns a family of exact sum comparisons. Small arbitrary rotations of the comparison subspace can destroy exact product solutions.

**Remove the comparison again.** The bare family of planes for every such $w$ still has only scalar freedom at fixed dates. Here is a proof that uses neither the rational form of $K$ nor the numerical samples $\pm1$. In an orthonormal frame with first direction the normalized projected $g$, write $K(d)=V_0^*U_d V_0$. The Riemann–Lebesgue lemma gives $K(d)\to L=\operatorname{diag}(\|P_0g\|^2,0)$ as $|d|\to\infty$. At fixed dates an intertwiner commutes with every return, thus also $L^2$ and $K(d)L^2$ by taking the second or third date of a loop far away. The first limit makes it diagonal. The second makes it scalar since $K'(0)$ has a nonzero $21$ entry by the moment inequality. Small transfers are invertible, so the same scalar propagates everywhere. The joint span is dense by the Fourier argument.

The projections are injectively labelled. Equality at two distinct dates would make the plane an invariant finite-dimensional space of the nontrivial shift $U_d$, whose only point spectrum here is the single ground line. A unitary taking planes to planes preserves their operator norm distances. [Affine rigidity](RULER.md) forces a shift and real scale. Iterating a scale of magnitude different from one, or its inverse, would preserve a positive distance while sending its time argument to zero. Reflection is excluded by the [lower-bound theorem for determinant phases](ORIENTATION.md) since the exterior-square reading has a positive measure of pairs involving the atom and arbitrarily large energies. Thus the bare planes again retain precisely translations among unitary relabellings.

One can now recover the actual test (4). Lift translations by fixing the stationary ray and use their generator with zero ground energy. Inside each $S_{f_z}$, the line of vectors $u$ for which $Hu\in S_{f_z}$ is precisely $[f_z]$. Indeed the extra component in (7) would produce an $x^2$ term, which cannot lie in the span since the support is infinite. The property is unchanged by affine recalibration of the generator. The closed span of the squares of these recovered rays is exactly the original range, by Fourier uniqueness for the damped sum measure. Thus discarding the comparison after forming the planes loses no information about that projection in this class.

**Discretize.** A finite approximation has a circle of readings and ordinary recurrence. The distinguished ray needs a different test since the finite product curve has a two-dimensional variation space even at its endpoints. [Finite construction and convergence](FINITE-CLOCK.md).

## 8. Checks and boundaries

The formal development works with measurable representatives locally integrable on the line, their $L^2$ conditions on the positive half-line, and equality there almost everywhere. Zero extension provides these representatives. The letter $z$ in some Lean files is the negative of the exponent parameter in (6).

| Part | Lean |
|---|---|
| From a product depending on the sum to an exponential | [Hankel](ModularTime/Hankel.lean), [Smoothed](ModularTime/Smoothed.lean), [RightSlope](ModularTime/RightSlope.lean), [SumKernel](ModularTime/SumKernel.lean) |
| Regular and exceptional rays, exact two-dimensional linear test | [TotalYes](ModularTime/TotalYes.lean), [SumDerivative](ModularTime/SumDerivative.lean), [SumSlope](ModularTime/SumSlope.lean), [ComparisonPlane](ModularTime/ComparisonPlane.lean), [OnlyGround](ModularTime/OnlyGround.lean) |
| All balanced readings, full real time and comparison | [EqualSplit](ModularTime/EqualSplit.lean), [from_one_test](ModularTime/FromOneTest.lean) |
| Direct moments, frame change, compressed energy | [DampedMoments](ModularTime/DampedMoments.lean), [MomentValues](ModularTime/MomentValues.lean), [PlaneIntegrals](ModularTime/PlaneIntegrals.lean), [TwoArea](ModularTime/TwoArea.lean) |
| Unlabelled time, loops and all invertible compatible maps | [SignedArea](ModularTime/SignedArea.lean), [BarePlanes](ModularTime/BarePlanes.lean), [TwoLoops](ModularTime/TwoLoops.lean), [FixedFiber](ModularTime/FixedFiber.lean), [classification](ModularTime/PlaneMaps.lean) |
| Equation, maximum, noncommuting product limit and exact probability | [InternalClock](ModularTime/InternalClock.lean), [InternalSignal](ModularTime/InternalSignal.lean), [SmallSteps](ModularTime/SmallSteps.lean), [StepSlope](ModularTime/StepSlope.lean), [TwoSources](ModularTime/TwoSources.lean), [observed_limit](ModularTime/Observed.lean) |

The representation of the Hilbert tensor product as a product $L^2$, its projection onto functions of the sum, the identification of column matrices with the indicated operators, Fourier uniqueness, and the extensions to other densities are written steps. The formal results start at the a.e. scalar equations and, for transfer, the moment forms. They do not assume an exponential solution to the functional equation or a postulated differential equation for the numerical signal. [Independent numerical checks](verification/comparison.py) test the physical formulas. A [second construction](WEIGHTED.md) explains the additional comparison modules between `SumKernel` and `TotalYes`.

## 9. What was known

* **Product tests.** Lichtenstein's 1982 characterization of highest-weight orbits by quadrics already identifies coherent states by testing a vector against itself in the symmetric square. See [Oszmaniec and Kuś, section 2](https://arxiv.org/pdf/1111.1005#page=4). [Montgomery and Giannakis, Definition 3.2](https://arxiv.org/pdf/2401.01295#page=11) recover points via $\Delta\xi=\xi\otimes\xi$ in reproducing kernel Hilbert algebras. The natural sum pullback on our continuum model, if considered as a map from the *one-copy* space, is unbounded since the positive density of $\mu*\mu$ is $2+s$. The datum here is the bounded projection onto the closed range in (4).
* **Functional equations.** The exponential form is classical Cauchy–Pexider and rank-one Hankel theory. [Charalambides](https://arxiv.org/abs/1203.5370) treats more difficult restricted equations. [Yafaev](https://arxiv.org/pdf/1304.2677#page=1) describes finite-rank integral Hankel kernels. Conservation of a sum also selects special product laws in classical exchange models, e.g. [Cirillo, Redig and Ruszel](https://arxiv.org/abs/1309.3916). The complex amplitudes, singular atom, and use of tangent spaces as conditional systems are relevant differences here.
* **Time from static algebraic data.** Positive translations from compatible modular inclusions are a major precedent, in particular the Borchers–Wiesbrock results discussed by [Neeb and Ólafsson](https://arxiv.org/abs/1704.01336). [Gogioso](https://arxiv.org/abs/1905.13111) derives quantum dynamical structures using complementary observables and clock groups. [Mendes and Soares-Pinto](https://arxiv.org/abs/1806.09669) study internal coherence in relational time. A binary projection with matched copies, a modular inclusion and a clock group are different inputs.
* **Dynamics and ambiguity.** [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885) already derive relative change from stationarity with a clock split. [Burgarth et al.](https://arxiv.org/abs/1305.6433) derive non-Abelian geometric dynamics from repeated projections. The separate work at `663f3bc` already supplies a general rule for time and a rest from questions. [Stoica](https://arxiv.org/abs/2608.16732) examines ambiguity given a clock split. His [positive-energy construction](https://arxiv.org/abs/2607.01296) addresses sharp intrinsic time and superpositions. Our readings are nonorthogonal and no monotone pointer operator, canonical commutation relation or sharp measurement of every date is asserted.

What appears distinctive is the complete inference from (4) using the exceptional ray and **the very same projection's first variation**, the return from unlabelled planes to the original comparison, and the exact measurable change in (3). We did not find this combination in the [search record](CONSENSUS.md). Absence from searches cannot establish priority. Theorems for this construction are not evidence that this particular projection occurs in nature.

