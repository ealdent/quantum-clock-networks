# The full spatial kernel and its profile dependence

Both modules concern the polynomial test space with the mixed Hessian
prescription, the smooth three-torus, any allowed interaction and any
cosmological constant.

## One lapse and the spatial kernel

For each prescribed nonzero lapse \(N\), including sign-changing ones,
`ADM.Quantum.H_filtration` in `DustKernel.lean` combines the nonzero
scalar Hessian with the single-lapse order argument. At level \(F_k\)
the frozen derivatives of order \(k\) vanish. The levels exhaust the
domain, \(F_0=0\), and
\[
 H_N F_k\subseteq F_{k+1},\qquad H_N p\in F_{k+1}\implies p\in F_k .
\]
Thus \(H_N\) is injective and has no nonzero polynomial eigenvector or
nonzero invariant subspace of bounded order. Every finite-dimensional
subspace has bounded order. This argument includes stationary points
of the potential.

The spatial kernel \(K=\bigcap_X\ker D_X\) contains the constant wave.
The identity \([D_X,H_1]=0\) lets us restrict \(H_1\) to \(K\).
Intersecting the levels with \(K\) preserves both properties, giving
a basis \(H_1^n p_i\) of the entire kernel by the filtered complement
construction. This basis depends on choices. It specifies neither a
preferred inner product nor the spectrum on a completion.

## Which profiles stay in the spatial kernel?

For each nonzero \(p\in K\), `DustRigidity.lean` proves
\[
 D_X H_N p = i H_{X(N)}p,\qquad
 H_N p\in K\iff (\forall X,\ X(N)=0)\iff N\text{ is constant}.
\]
The first equivalence uses injectivity for every nonzero lapse.
The second tests the three coordinate fields and uses the vanishing
Fréchet derivative of the periodic function on its connected cover.

The first Taylor coefficient of a formal dust history is
\(-iH_T p\). On any fixed nonzero initial wave it distinguishes all
profiles by linearity in the lapse and injectivity. With invariant
initial data, this coefficient belongs to \(K\) exactly for constant
profiles. In that case every coefficient belongs to \(K\), by the
uniform power formula and homogeneous scaling. The sine profile gives
an explicit failure at first order. The same equivalence holds for
every homogeneous solution with nonzero initial data by classification.

The full spatial equation includes a derivative of the profile. These
results concern the field part at fixed profile. They imply no
obstruction to the combined equation and no Hilbert-space no-go.
