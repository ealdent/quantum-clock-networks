# Which records reach a late reader?

[Study 26](README.md) · [The geometric limit](Broadcast.md) · [Spectrum](Matter.md) · [A packet writer](Packets.md)

For a particular class of field models there is a more precise answer than an upper bound on one fidelity. A diamond expanding at a fraction $\beta$ of light speed asymptotically reveals **exactly the outgoing modes whose velocities are inside its aperture**. This is an assertion about every bounded local readout, including one optimized separately at each date. It is not an identification of individual particles by a specified detector.

## Statement and hypotheses

Take the flat model and write $T(t,z)=\exp i(tH-zP_{\rm sp})$ in physical space coordinates, $P_{\rm sp}=Q-P$ in the [earlier convention](LightCone.md). At date $t\to+\infty$ take the diamond based on the open spatial interval $(a_t,b_t)$ on that slice. Suppose
$$
a_t/t\longrightarrow l,\qquad b_t/t\longrightarrow r,\qquad l\le r .
$$
Let $M_t$ be the algebra of that room. For a massive neutral boson of mass $m>0$ use the one-particle velocity $v(p)=p/\sqrt{p^2+m^2}$. Let $K_i,K_o$ be the one-particle subspaces on $l<v<r$ and its exterior. Boundary velocities have zero spectral projection. Use the outgoing isometry
$$
J:\mathcal F(K_i)\otimes\mathcal F(K_o)\longrightarrow\mathcal H
$$
from symmetric Fock space to the scattering sector, and $\mathcal D=\mathcal B(\mathcal F(K_i))\otimes 1$.

It suffices to assume the following **local approximation property**.

* For a dense set of one-particle directions in $K_i$, both a Weyl unitary and its adjoint can be approximated on $J$ by local contractions in $M_t$ and their adjoints, strongly as $t\to\infty$. Allow real finite linear combinations of the directions, including both quadratures, in the sense of products of Weyl operators.
* The same assertion holds for $K_o$ using $M_t'$.

These properties hold for free massive scalars, with any finite number of species. Below we also give a derivation under conventional massive Haag–Ruelle assumptions. Neither the presence of such fields nor asymptotic completeness is a consequence of the clock tests alone.

For any fixed finite-dimensional preparation code $V:\mathbb C^n\to\mathcal F(K_i)\otimes\mathcal F(K_o)$ an isometry, **all accessible effects converge in Hausdorff distance in matrix norm**,
$$
\{V^*J^*EJV:0\le E\le1,\ E\in M_t\}
\longrightarrow
\{V^*EV:0\le E\le1,\ E\in\mathcal D\}.
$$
The same holds for the set of decoded channels to any fixed matrix algebra, in diamond norm. The limiting experiment is just tracing out the exterior Fock factor. This permits arbitrary entanglement across the two factors in the code.

* A fixed finite code in a sublinearly growing room at rest ($l=r=0$) loses **all** its information. Its best Bell fraction tends to $1/d^2$, even below the universal classical ceiling $1/d$.
* For $l=-\beta,\ r=\beta$, any code supported on slower outgoing packets can be recovered arbitrarily well as $t\to\infty$. For each $\beta>0$ there exist such nontrivial codes.
* At $l=-1,\ r=1$ the limiting experiment is the identity on the sector. No convergence uniform over all codes is asserted. Under completeness the sector is the whole vacuum Hilbert space.

This uses a mass scale and asymptotic particle propagation. It does not exclude memories in other sectors. [Lifetime access](Tube.md) concerns products across an entire tube. Single late windows shrinking **relative to their distance** can lose all information even while their union generates the full algebra.

## Why no other decoder can do better

Take any sequence of dates tending to infinity and local contractions $A_t$. A subnet of $J^*A_tJ$ has a weak operator limit $A$. For any outside Weyl unitary $U$ with approximants $B_t\in M_t'$, pass to matrix elements of
$$
A_t B_t=B_t A_t
$$
on the range of $J$. The errors in replacing $B_tJ y$ by $JUy$ and $B_t^*Jx$ by $JU^*x$ go to zero uniformly in $A_t$. Thus $AU=UA$. The outside Weyl algebra acts irreducibly on its Fock factor, so $A\in\mathcal D$. Positivity and the effect inequalities survive weak limits. For channels apply this simultaneously to all finitely many output matrix units. Positivity of the block Choi matrix and unitality survive compression and weak limits. Compression to the finite code now gives ordinary norm convergence. This is the upper inclusion even for moving choices of detector.

In the other direction the inside Weyl unitaries generate $\mathcal D$ by irreducibility and have strongly convergent local representatives on $J$, as do their adjoints. So do fixed star polynomials, with a uniform bound depending on the polynomial, by telescoping products. For a self-adjoint contraction approximate it strongly on any finite set first by bounded self-adjoint polynomials, using Kaplansky density and norm approximation. Clip their real spectra to the required interval, also on the physical side. Polynomial approximation of the continuous clipping function on the common bounded interval justifies this step. The interval $[0,1]$ gives the effects.

For a channel use the local unitary dilation of [Broadcast](Broadcast.md) on the inside factor. Take a bounded self-adjoint logarithm on that factor with the finite ancilla. Approximate it in the same way with matrix coefficients, exponentiate, and compress the output units. This preserves the normalization of the channel exactly. For each specified finite tolerance these constructions work for **all** sufficiently large dates. A finite net in the compact limiting set gives uniform approximation of that set. Compactness of the finite input and output matrix spaces on bounded sets and the preceding subnet argument give the other Hausdorff inclusion. All norms on these finite-dimensional spaces are equivalent.

## Free model verification

Use the massive scalar one-particle space $L^2(\mathbb R,dp)$ with $\omega(p)=\sqrt{m^2+p^2}$. The local real subspace at a time slice is generated, up to convention-dependent constant normalizations, by
$$
e^{it\omega}\big(\omega^{-1/2}\widehat f + i\,\omega^{1/2}\widehat g\big)
$$
for real smooth Cauchy data $f,g$ supported in the spatial base. One may approximate such slice fields by smooth spacetime smears in the diamond. With a positive separation from the interval, exterior data give operators in the commutant by locality. These are the usual Klein–Gordon fields. For the relation between the massive free field wedge and the two opposing light-ray groups see [Bischoff and Tanimoto, §5](https://arxiv.org/pdf/1305.2171#page=30) and the [common laboratory](Undamping.md) with scalar positive matrices.

For a desired smooth compactly supported momentum packet $h$, set $h_t=e^{-it\omega}h$. Split it into its real spatial parts by $Cf(p)=\overline{f(-p)}$,
$$
\widehat f_t=\omega^{1/2}(h_t+Ch_t)/2,\qquad
\widehat g_t=\omega^{-1/2}(h_t-Ch_t)/(2i).
$$
Assume the velocity support stays strictly inside $(l,r)$. Multiply both data in position space by a smooth cutoff of $z/t$ equal to one on a neighborhood of that support and supported inside $(l,r)$. The discarded parts go to zero in $L^2$ and $H^1$ respectively. Indeed outside that neighborhood the gradient of the phase $pz-t\omega(p)$ is bounded below in magnitude by a positive constant times $|z|+t$ on the compact support. Repeated integration by parts in $p$ controls the functions and their first spatial derivatives by arbitrary inverse powers. Conjugation in position space preserves these bounds. The reconstructed packet therefore converges to $h$. Weyl operators are strongly continuous in one-particle norm. Exterior packets use cutoffs entirely outside $[l,r]$, with the two components separated if needed. Removing the finitely many boundary velocities loses no one-particle norm. This proves both local approximation properties in this model, without presupposing propagation of information at the packet velocity.

## Extension to neutral massive scattering

Here are explicit sufficient field-theory inputs for an interacting version. Use local observables, a unique vacuum, an isolated massive shell, a gap above the vacuum, smooth almost-local creation operators with compact energy-momentum transfer near the shell, and the usual outgoing Haag–Ruelle isometry for separated velocities. Require the standard compact-spectral-subspace bounds and packet localization estimates described below. See [Dybalski and Gérard, Proposition 6.2, Lemma 6.4 and Theorem 6.5](https://arxiv.org/pdf/1308.5187#page=18). Their hypotheses are a sufficient example. No claim about charged particles, infraparticles or arbitrary scattering completeness is made.

Let $A_t(f)$ be a Haag–Ruelle creation approximant with smooth compact momentum profile $f$. It creates a fixed one-particle vector $h(f)$ from the vacuum. Both $A_t(f)$ and its adjoint on each compact energy-momentum subspace have norm bounded by $C\|f\|_2$ independently of $t$. The constant may depend on the fixed almost-local operator and the spectral region. Products of a fixed number of these approximants still have uniform bounds on any fixed bounded energy input, because their energy transfers are in fixed compact sets. Choose creation operators with supports in arbitrarily small boxes about a point of the shell, with no other vacuum spectrum in the transfer support. Their single-particle vectors and smooth momentum cutoffs span a dense subspace by cyclicity, spectral smearing and the shell projection.

The spatial integral defining $A_t(f)$ may be restricted to any fixed open velocity neighborhood of the packet up to norm error decreasing faster than any inverse power. Use the nonstationary-phase estimate above on the spatial tails. Replace the almost-local translate at each point in the remaining integral by a strictly local approximant in a room of radius a sufficiently small constant times $t$. The integral of its error still vanishes, since the volume and the norm of the spatial weight grow at most polynomially. Thus disjoint closed velocity supports give rapidly vanishing commutators, including adjoints. For a packet strictly inside or outside the aperture these approximants are in the required room or its commutant.

An extra step is needed. The disjoint-velocity theorem by itself does not assert strong convergence of the creator on a state with an overlapping packet. The following reduction gives the needed core convergence in one spatial dimension.

1. **Two creators.** Divide the common compact momentum range into short intervals. Trim their endpoints and use smooth disjoint cutoffs, making the uncovered $L^2$ errors arbitrarily small. The uniform product bounds control those errors, also for the target Fock product. Terms from different intervals have disjoint velocity supports by strict monotonicity of $p/\omega(p)$ and the usual scattering limit applies for each fixed partition. The same-interval terms are mutually orthogonal across intervals. Their **total spatial momenta** lie in the disjoint doubled intervals, by the spatial smearing transfer law. The target terms have the same supports by translation covariance. Thus the squared norm of the sum of the diagonal errors is at most
$$
C^2\sum_j\|f_j\|_2^2\|g_j\|_2^2
\ \le\ C^2\|f\|_2^2\max_j\|g_j\|_2^2\longrightarrow 0 .
$$
The constant is independent of the number of cuts. Take the large date limit for a fixed partition before refining.
2. **One annihilation.** Use transfer boxes of energy width much smaller than the gap. Split the other profile into a part close enough in momentum to the creator that the energy difference is below the gap, and a part with separated velocity support. On the first part $A_t(f)^* B_t(g)\Omega$ must be in the vacuum space. The coefficient is exactly the one-particle inner product. On the other part commute through and use $A_t(f)^*\Omega=0$. A finite initial partition into small boxes suffices for any compact profile.
3. **Spectators.** Test on finite products whose existing packets are mutually velocity separated. Split the new profile smoothly so that each part meets at most one old velocity support, and stays at positive distance from the others. Commute those others to the left. The rapid commutator errors dominate all polynomial factors. For a creation with one overlap apply the two-packet result on the vacuum, keeping the other creators outside the pair. To justify their action on its limit, approximate that limiting pair first by the off-diagonal finite sums above, all disjoint from the spectators. Uniform spectral bounds control the discarded terms. For annihilation the pair reduction already leaves the vacuum. Replacing the original products at date $t$ by their scattering limits before applying the new operator is also justified by the uniform compact-energy bound. This proves convergence on a dense finite-particle core to the Fock creators and annihilators. Separated products are dense on each finite particle sector since the coincidence diagonals have zero measure.
4. **Bounded observables.** Add the adjoint to obtain a bounded self-adjoint local approximant $L_t$ at each date. Its norm need not be uniform. On the indicated core, $L_t J x\to J Lx$ for the Segal field $L$. The finite-particle core is a core for $L$ by analytic vectors and the fixed-sector bounds. On $(L\pm i)x$ the resolvent error is at most $\|(L_tJ-JL)x\|$. Density and the contractive resolvents give convergence on all embedded vectors. Polynomials in the two resolvents approximate functions vanishing at infinity. For $e^{is\lambda}$, first insert a continuous compact cutoff equal to one on a large central interval. Its error on the given vector is small by spectral tails, and the same is then true on the physical side by convergence for that cutoff. This gives the desired Weyl approximants and their adjoints on $J$, including when its range is proper.

The free proof and the scattering extension use Hilbert space representations and external field-theory input. The clock conclusions apply under the stated local approximation property, so they do not depend on extending the scattering result to any other theory.

## Verification

[Collision](formal/Collision.lean) checks the overlapping-packet reduction from the partition data, including the norm estimate for doubled intervals and order of limits. [SectorLimit](formal/SectorLimit.lean) and [ScatteringCore](formal/ScatteringCore.lean) prove the dense-vector argument, product limit and passage to resolvents and Cayley unitaries. One can use the latter as generators instead of exponentials since they generate the same spectral algebra. [BeyondWindow](formal/BeyondWindow.lean) proves the commutation of the compressed weak limit with every exterior strong limit. [CodeLimit](formal/CodeLimit.lean) checks the final Hausdorff argument given compactness and the two approximation properties on the code. The field-theory inputs, spectral support and cutoff constructions, Fock irreducibility, matrix dilations and continuity of functional calculus are written. [Numerical test](checks/velocity.py) propagates both slow and fast packets.
