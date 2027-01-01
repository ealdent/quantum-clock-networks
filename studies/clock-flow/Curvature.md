# One clock allows both a recurrent and a nonrecurrent universe

[Study 26](README.md) · [One line](CausalLine.md) · [Checking a pair](Square.md) · [Flat geometry](LightCone.md) · [Flat spectrum](Matter.md) · [Finite tests of a return](Return.md)

**Keep the state, the laboratory algebra, the first clock and all its experiments fixed.** In one realization two different choices of the second clock pass the individual recognition tests. In one case the sum of the two positive generators gives a nonrecurrent flow off the vacuum. In the other case every state returns exactly. One mixed commutator experiment separates these particular alternatives.

This is a counterexample to determining the joint flow from one clock, even when one is promised another clock of the opposite orientation. The two models differ in the second set of accessible probes. They are distinguishable once these are specified.

## Use what the first clock already supplies

Take any first standard inclusion $N_+\subset M$ of [CausalLine](CausalLine.md) with vacuum $\Omega$. Use the sign conventions of [Square](Square.md). The corresponding strongly additive Möbius net $\mathcal A$ on the projective line has
$$
M=\mathcal A(0,\infty),\quad
U(a)\cdot M=\mathcal A(a,\infty),\quad N_+=U(1)\cdot M,
\qquad D_s:\xi\mapsto e^s\xi .
$$
A dot means conjugation. $U(a)$ implements $\xi\mapsto\xi+a$. The reconstruction, geometric modular action and vacuum representation of $\mathrm{PSL}(2,\mathbb R)$ are established results. See [Guido, Longo and Wiesbrock, Theorem 1.2](https://arxiv.org/pdf/hep-th/9703129#page=6) and [Corollary 1.7](https://arxiv.org/pdf/hep-th/9703129#page=10).

For $c>0$ take as the second probe algebra
$$
N_-^{(c)}=M\cap (U(1/c)\cdot M)'=\mathcal A(0,1/c).
$$
The equality uses duality on the line for the strongly additive net. At $c=1$ this is just the relative commutant of the first inclusion. The vacuum is cyclic and separating for this interval and for its relative commutant in $M$, which contains $\mathcal A(1/c,\infty)$. Dilations into the smaller interval occur at $s\le0$, the required opposite sign. This gives the second test with coverage by the converse in [CausalLine](CausalLine.md).

Let $J$ here denote the Möbius element $\xi\mapsto-1/\xi$ and its unitary implementer. Then
$$
V_c(b)=J U(-cb)J^*:\xi\longmapsto\frac{\xi}{1+cb\xi},\qquad
Q_c=cJPJ^*\ge0,\qquad V_c(b)=e^{-ibQ_c}.
$$
Indeed $V_c(1)\cdot M=N_-^{(c)}$, $V_c$ fixes the vacuum and $D_s V_c(b)D_s^*=V_c(e^{-s}b)$. These identify the canonical group. For example the modular group of $N_-^{(c)}$ in the same normalization is $V_c(1)D_s V_c(-1)=V_c(1-e^{-s})D_s$. Its derivative at zero gives the generator difference in [Square](Square.md), first on smooth group vectors and then by closure. An invariant dense space of smooth vectors is a core for each subgroup generator. To see this, a vector orthogonal to either deficiency range would have matrix coefficients against the smooth orbits solving $f'=\pm f$ on the whole real line. Boundedness forces these coefficients to vanish. Density follows by smoothing with a group approximate identity.

## A mixed experiment

For $a,b>0$ set $h=cab$, $k=1+h$, $F=U(a)V_c(b)$ and $G=V_c(b)U(a)$. The exact exchange rule is
$$
\begin{pmatrix}1&a\\0&1\end{pmatrix}
\begin{pmatrix}1&0\\cb&1\end{pmatrix}
=
\begin{pmatrix}1&0\\cb/k&1\end{pmatrix}
\begin{pmatrix}1&ak\\0&1\end{pmatrix}
\begin{pmatrix}k&0\\0&1/k\end{pmatrix},
\qquad
F=V_c(b/k)U(ak)D_{2\log k}.
$$
The two orders give
$$
F\cdot M=\mathcal A(a,a+1/(cb)),\qquad
G\cdot M=\mathcal A(a/k,1/(cb)).
$$
Both endpoints of the first interval lie strictly to the right of their counterparts. The algebras are incomparable. Each interval has an open subinterval outside the other. Its algebra commutes with the other algebra by locality. If it also belonged to the other algebra it would be scalar by factoriality, whereas all nonempty interval algebras are Möbius images of the nontrivial factor $M$.

The final algebras **commute elementwise exactly when $h\ge1$**. At equality they share only an endpoint. Below the threshold their intersection contains the nonabelian algebra of the overlap. The same threshold holds for the two *single* displacements $U(a)\cdot M$ and $V_c(b)\cdot M$.

By contrast, for a commuting pair as in [LightCone](LightCone.md), both single displacements contain the common final nonabelian factor. This also gives a simple obstruction. Requiring arbitrary operations from the two single displacements to commute at even one positive pair of steps rules out the flat compatibility test.

For a calibrated comparison at $a=b=c=1$ choose self-adjoint contractions $X,Y\in M$ with
$\eta=\|[X,Y]\Omega\|^2>0$. They exist by noncommutativity and separation. Test
$$
\big\|[F X F^*, G Y G^*]\Omega\big\|^2.
$$
The answer is zero here and exactly $\eta$ for the flat pair because there $F=G$ and $F\Omega=\Omega$. Absolute error below $\eta/2$ suffices to distinguish the two predictions. This comparison requires access to the transported probes, or an independent way to determine the same matrix elements. A single agreement with the flat prediction cannot establish universal compatibility.

## A different geometry and an exact return

There is a natural two-dimensional geometry on these interval labels. Write $(l,r)$ for the ordered endpoints in a finite chart. Möbius transformations preserve
$$
d\tau^2=\frac{dl\,dr}{c(r-l)^2}
=\frac{dt^2-dx^2}{4c x^2},\qquad
t=(l+r)/2,\quad x=(r-l)/2 .
$$
The product of differentials denotes the quadratic form. Invariance follows by differentiating the fractional linear action at both endpoints and canceling the denominators in their difference. In the chart $u=l,\ v=1/(cr)$ around the original half-line the same form is
$$
d\tau^2=-\frac{du\,dv}{(1-cuv)^2}.
$$
At the origin $(0,0)$ the inward generators move along the positive $u,v$ axes. The stabilizer consists of dilations acting by $(u,v)\mapsto(e^s u,e^{-s}v)$. Thus an invariant metric can only have a cross term there. We normalized the tangent $(1,-1)$ to unit positive squared length as in the flat model. Transitivity fixes the metric elsewhere. Inward displacements are spacelike or null under this convention. The displayed half-plane metric is a patch of two-dimensional anti-de Sitter space of radius $1/(2\sqrt c)$ in these units. For the relation between a boundary interval net and bulk wedge algebras see [Rehren, §2](https://arxiv.org/pdf/hep-th/9905179#page=11). Interpreting these labels as a physical bulk requires an identification of local observables. The illustrative geometry does not imply a gravitational field equation.

Take the generator of joint future displacement at the origin, the closure of $P+Q_c$ on smooth vectors. Exponentiating its Lie algebra element gives
$$
\exp\left(s\begin{pmatrix}0&1\\-c&0\end{pmatrix}\right)=
\begin{pmatrix}
\cos w & \sin w/\sqrt c\\
-\sqrt c\sin w & \cos w
\end{pmatrix},\qquad w=\sqrt c\,s .
$$
The unitary implementing this matrix has derivative $i(P+Q_c)$ there on the common smooth core. The sum is nonnegative. Locally its orbit of the half-line has $u=-v=\tan(w)/\sqrt c$, so $d\tau^2=ds^2$. At $s=\pi/\sqrt c$ the matrix is $-I$, the identity in the represented projective group. No smaller positive $s$ preserves the half-line with its ordered endpoints. Distinct intervals have distinct algebras by the subinterval argument above. The whole unitary group therefore has that least positive period. Its generator has spectral support contained in $2\sqrt c\,\mathbb N_0$ by the spectral theorem. Some states may have shorter periods.

This return concerns the specified vacuum representation. Unwrapping the time coordinate of the metric alone leaves these operators periodic. Other representations on a covering space would need separate analysis.

## Keep the first clock literally identical

Use the single-species version of [the current construction](Undamping.md) with first generator multiplication by $\lambda$ on the one-particle space $L^2(\mathbb R_+,d\lambda/\lambda)$, lifted to the vacuum Fock space. For the **flat** second choice take multiplication by $m^2/(4\lambda)$ with $m>0$, lifted in the same way. The strip reflection proves standardness of this second inclusion and the generators commute. See [Longo and Witten, §2](https://arxiv.org/pdf/1004.0616#page=5) for the one-particle realization. The one-particle energy $\lambda+m^2/(4\lambda)$ has absolutely continuous spectral type by change of variables on its two monotone branches. The critical point has measure zero. On each positive particle sector fix all variables but one and use Fubini to reach the same conclusion for the sum. Hence every vector orthogonal to the vacuum has autocorrelation tending to zero.

On this **same** Fock space and with this same $M,\Omega,U$ choose $N_-^{(1)}$ instead. All the first clock data survive exactly and the total flow now returns after $\pi$. The choice of second algebra and the mixed experiment are physically consequential. This construction does not classify all incompatible pairs. In particular an arbitrary failure of the flat test does not identify curvature. Both models use a choice of observable algebra and the interpretation of a positive generator as time. Neither entails the passage of time.

The operator identifications, field realization and geometric arguments here are written proofs.

## Even two separately calibrated clocks leave the matter content open

We can keep the geometry flat and make a different comparison. Use two independent copies of the same current. Keep $P$ equal to multiplication by $\lambda$ on both species before the Fock lift. In the first model put $Q=1/\lambda$ on each. In the second use $1/\lambda$ and $9/(4\lambda)$. Both pairs pass every flat compatibility test. The second clock **in isolation**, including the state, laboratory and modular action, gives the same statistics after identifying its probes by a dilation of only the second species. In fact the dilation scaling $\lambda$ by $4/9$ preserves $M,\Omega$, commutes with the common dilations, and conjugates the first $Q$ to the second. Use the identity for the first-clock probes. The two identifications cannot be combined.

To prove this last claim, measure the joint mass $2\sqrt{PQ}$. On the one-particle space the first model has only mass 2, the second has 2 and 3. For any $n$-particle configuration the [broken path inequality](formal/TwinClock.lean) gives
$$
2\sqrt{(\textstyle\sum p_i)(\sum q_i)}\ \ge\ 2\sum\sqrt{p_iq_i}\ \ge\ 2n.
$$
Thus the difference survives on the full Fock space. No boost or change of units can alter the number of distinct masses strictly between zero and twice the smallest positive mass. With a fixed countably infinite family of species we can prescribe **any relatively closed subset of $[2,4)$ containing 2** as the positive mass support below 4. Assign a countable dense subset of it, including 2, to the species, allowing repetitions. Use the direct sum of species dilations and the same argument. Support may include non-atomic limit points. The countably many species need no thermodynamic compactness assumption here.

This is a limitation on **separate** calibration. A joint measurement of the two generators is allowed to reveal which model one has. [SecondClock](formal/SecondClock.lean) verifies the fractional linear exchange on the positive chart, the endpoint inequalities and threshold identification of $c$, and the exclusion of multiparticle masses below 4 from the stated momentum data.
