# Recovering sharp quadratures from bounded readings

These proof details accompany [the calibration result](TorusSharp.md). Notation is local to each section.

## Canonical shear pairs on the neutral Fock space

`ADM.Quantum.Sharp.Free.realization` constructs five pairs on one invariant domain for every positive ℏ. The Hilbert space is the existing translation-neutral sector of all shears and waves. The domain consists of finite linear combinations of **all** zero-total-momentum occupations. In particular, it includes states with balanced charged waves. The insertion `j` is injective and has dense range. It sends `ground` to the physical vacuum.

Adding a shear quantum changes no translation charge. On a number ket, creation multiplies the raised ket by √(n+1), while removal multiplies the lowered ket by √n and kills an empty slot. These actions are adjoint on the domain. With

\[
 Q_i=(a_i+a_i^\dagger)/2,\qquad
 P_i=-i\hbar(a_i-a_i^\dagger)
\]

both operators are symmetric there. The position operators commute with one another, as do the momenta, and \((i/\hbar)[P_i,Q_k]=\delta_{ik}I\) holds on every core vector. `scaled` allows distinct nonzero real units for each position and reciprocal units for momentum.

The vacuum means vanish. Its second moments are \(\langle Q_i Q_k\rangle=\delta_{ik}/4\), \(\langle P_i P_k\rangle=\hbar^2\delta_{ik}\) and \(\langle Q_i P_k\rangle=i\hbar\delta_{ik}/2\). In a unit occupation ket with n quanta in slot i, the squared norms are \((2n+1)/4\) and \(\hbar^2(2n+1)\). Hence each operator has unbounded error against every bounded detector on the core unit sphere (`Unbounded.gap`).

This isolates the role of bounded clipping. The neutral space and its vacuum already admit sharp canonical variables once unbounded operators are allowed. The construction makes no identification with a clipped metric, no claim that the interacting evolution preserves the core, and no assertion about self-adjoint extensions or unreduced constraints.

## Essential self-adjointness on the neutral core

Import `TorusSharpDomain` and open `ADM.Quantum.Sharp.Free`. The theorems
`Q_maximal i` and `P_maximal h i` apply to every shear and every real `h`,
including zero. Given a proposed pair `(x,y)`, apply either theorem to
`x y` and prove the inner-product identity for each core vector.
`weak_of_mem_closure` with `Q_sym i` or `P_sym h i` gives the converse.
Thus the weak adjoint graph equals the closure of the core graph for the
ordinary product max norm. This identifies the domains. Invariance under a
particular evolution still requires its weak identities.

For each fixed spectator, Bessel's inequality gives square-summable number
coefficients. The imaginary part of the recurrence at a nonreal eigenvalue
gives a nonnegative, nondecreasing boundary current. If positive anywhere,
the neighboring squared coefficients would dominate a positive multiple of
the harmonic series on a tail. This excludes both deficiency spaces without
dividing by any ladder weight. On the closed graph the map sending
`(x,y)` to `y − i x` has closed range by the squared norm identity and
dense range by the negative deficiency equation. The positive equation
then forces each weak pair to coincide with a closed graph pair.

## One core for all ten neutral shear operators

Import `TorusSharpJoint` in `ADM.Quantum.Sharp.Free`. With nonzero real
\(h\), let \(x\) have graph values \(q,p\) for \(Q_i,P_{h,i}\).
In the neutral occupation basis the two weak graph equations give
separate square-summable ladder images

\[
 (a_i x,\; a_i^\dagger x)
    = (q+\tfrac12(-ih)^{-1}p,\; q-\tfrac12(-ih)^{-1}p).
\]

Shifting the occupation index upward is injective and the lower
ladder vanishes on missing occupations. Thus reindexing the Hilbert
basis expansions gives strong convergence of each ladder on ordinary
finite truncations of the input. `finitePart_pair` allows **any**
cofinal finite occupation truncation. `joint_core` extracts one
sequence for all vectors, slots and nonzero momentum units. The graph
assumptions for each slot apply to its own two conjugate operators.

`weak_of_joint_core` transfers a core commutator by approximating the
right input in the two graph norms. For `graph_canonical` the two inputs
need only lie in the two closed domains of a single slot.
`graph_relations` on the common domain gives

\[
 \langle P_i x,Q_k y\rangle-\langle Q_k x,P_i y\rangle
   =-ih\,\delta_{ik}\langle x,y\rangle,
\]

as well as the vanishing position-position and momentum-momentum
forms. The inner product is linear in the second slot. These identities
do not require any composite unbounded operator to act on either input.

## Scalar decoding of the saturated shear

Import `TorusSharpDecode` and use `ADM.Quantum.Sharp`. For \(a,k>0\),
the symbol `meter a k` applies the additional saturation to the original
clipped shear **before Gaussian averaging**. By `meter_eq` this gives
exactly \(\max(-a/2,\min(a/2,kx))\). It agrees with the original shear
in the central linear region and removes its transition overshoot.

Write \(f(t)=\mathrm{smear}(\mathrm{meter}\ a\ k)(t)\). The translated
integrands are ordered for \(s<t\). At \(x=-s/2\) the lower symbol is zero
and the upper one is positive. Continuity and positivity of the Gaussian
kernel give strict inequality for the integrals. `meter_strict` and
`meter_range` identify a strictly increasing continuous response with
range \((-a/2,a/2)\).

For \(L\ge0\), `decode a k L` first clamps a reading to
\([f(-L),f(L)]\), then inverts \(f\) there. On all real readings this is
continuous and bounded in magnitude by \(L\). On the response itself,

\[
\mathrm{decode}(f(t))=\max(-L,\min(L,t)),\qquad
|\mathrm{decode}(f(t))-t|=\max(0,|t|-L).
\]

`decode_recover` gives exact inversion on \([-L,L]\). `decode_limit` gives
pointwise convergence as \(L\to\infty\), and `decode_dominated` bounds
decoded values by \(|t|\) for subsequent vector convergence arguments.

This result concerns the scalar Gaussian response. It requires a modified
meter symbol and a nonlinear decoding of its averaged response. It does
not assert an exact canonical commutator for a bounded meter or a bounded
inverse on the full response range.

## Polynomials of a bounded reading recover the position multiplier

Import `TorusSharpApprox` in `ADM.Quantum.Sharp`. Fix \(a,k>0\) and write
\(f(t)=\mathrm{smear}(\mathrm{meter}\ a\ k)(t)\). For each \(n\ge0\),
`polynomials ha hk n` chooses a real polynomial \(p_n\) within \(1/(n+1)\)
of `decode a k n` uniformly on \([-a/2,a/2]\) by Weierstrass approximation.
The choice is independent of the state. `polynomials_estimate` gives

\[
  |p_n(f(t))-t| < (n+1)^{-1} + \max(0,|t|-n).
\]

The sequence converges uniformly on each compact coordinate interval and
satisfies \(|p_n(f(t))|\le |t|+1\) everywhere. For \(v\in L^2(\mathbb R)\)
with \(w(t)=t v(t)\in L^2\), `spectral_limit` gives
\(p_n(f(\cdot))v\to w\) in \(L^2\). The proof uses the square-integrable
bound \(2|w(t)|+|v(t)|\) on the error. Equalities of representatives hold
almost everywhere.

The theorem concerns convergence on the natural domain of the unbounded
multiplier. It gives no operator-norm convergence and prescribes no
polynomial degree or optimal coefficients. Identifying the polynomial
operators in the physical representation is a separate step.

## A quarter-turn of the one-mode detector

Import `TorusSharpRotate` and open `ADM.Quantum.Sharp`. For a bounded continuous real symbol \(f\), `quant hf hC` measures \(f(\operatorname{Re} z)\) by anti-Wick quantization and `imagQuant hf hC` uses \(f(\operatorname{Im} z)\).

The complex linear isometric equivalence `rot` acts on the entire one-mode Fock space. On an occupation vector of degree \(n\) its phase is \(i^n\) and the inverse phase is \((-i)^n\), by `rot_basis` and `rot_symm_basis`. By `rot_vector` the corresponding coherent label moves from \(z\) to \(iz\).

For every one-mode vector \(v\), `rotate_quant hf hC v` proves
\[
  \operatorname{imagQuant}(f)\,\mathrm{rot}\,v
  =\mathrm{rot}\,\operatorname{quant}(f)\,v.
\]
The proof rotates both coherent vectors in a matrix element and uses invariance of the area integral and \(\operatorname{Im}(iz)=\operatorname{Re}z\). `rotate_symm_quant` gives the inverse relation. This gives unitary equivalence of the bounded detectors. It makes no simultaneous measurement or unbounded operator domain claim.

## One shear with arbitrary neutral spectators

For each physical occupation μ and homogeneous shear i, `Sharp.Free.spectator i μ` removes all quanta of that shear and fills the resulting slot with an arbitrary one-mode Fock state. All other occupations remain fixed. The removed quanta have zero translation charge, so every inserted state is still physical. This is an isometry even when μ contains charged waves with zero total momentum.

Write V for this isometry and n for the occupation of i. The checked identities are

\[
V|n\rangle = j e_\mu,\qquad
V\,\mathrm{ladder}(n)=2j Q_i e_\mu,\qquad
V\,\mathrm{rot}(\mathrm{ladder}(n))=i^n j P_{1,i} e_\mu .
\]

The raising and lowering terms have relative phases \(+i\) and \(-i\) after removing \(i^n\). The lowering coefficient vanishes at zero occupation.

The same V intertwines any bounded, measurable real anti-Wick symbol depending on that single complex label. In particular, `spectator_real` and `spectator_imag` transfer continuous bounded meters of the two quadratures. `exists_spectator` collects both transfer laws with the three vector identities. These statements allow one-mode estimates to be applied to every neutral number ket. They do not assert convergence of a meter sequence or uniform bounds in occupation number.

## Quadratic estimates on overlapping invariant ranges

Import `TorusSharpOrder` in `ADM.Quantum.Sharp`. Let \(V_i:F\to E\)
be complex linear isometries into a Hilbert space. Assume the span of
their ranges is dense. Let bounded self-adjoint \(S,T\) intertwine the
\(V_i\) with \(s_i,t_i\). Then `quadratic_of_fibers` gives

\[
 \big[\forall i,u,\ \|s_i u\|^2\le 2(\|t_i u\|^2+\|u\|^2)\big]
 \implies \forall x,\ \|Sx\|^2\le 2(\|Tx\|^2+\|x\|^2).
\]

Neither disjointness nor orthogonality of the ranges is required. The
operators \(S,T\) need not commute. Invariance matters because checking
a quadratic form only on individual lines can miss cross terms.

The proof applies `positive_of_invariant` to \(B=2(T^2+I)-S^2\).
For a general bounded self-adjoint \(B\) positive on each invariant
range, set \(C=B/(1+\|B\|)\) and \(A=I-C\). Positivity tested at \(Ax\)
and \(\|C\|\le1\) give \(\|Ax\|\le\|x\|\) on each range.
Thus every finite sum has a bounded orbit under \(A\), with a bound
depending on its decomposition. Self-adjointness gives

\[
 \|A^{n+2}x\|^2-2\|A^{n+1}x\|^2+\|A^nx\|^2
 =\|(I-A^2)A^nx\|^2\ge0.
\]

A bounded convex sequence cannot start by increasing. This proves
contraction on the span, hence everywhere by continuity, and proves
global positivity of \(B\). `positive_of_fibers` accepts explicit
intertwiners instead of range membership. These results apply to each
bounded decoder polynomial separately. Passing to an unbounded limit
requires its own domain and convergence argument.

## The sharp graph from a single detector sequence

Import `TorusSharpCriterion` in `ADM.Quantum.Sharp.Free`. Write \(j\)
for insertion of the finite neutral core, \(L\) for its linear operator
and \(G\) for the closure of the graph on that core. Suppose \(b\ne0\)
is real, \(L\) satisfies `Maximal`, and bounded self-adjoint \(S_n\) obey

\[
 S_n jz\longrightarrow b j(Lz),\qquad
 \|S_n v\|^2\le 2(\|S_m v\|^2+\|v\|^2)\quad(n\le m).
\]

* `graph_iff_tendsto` proves \((x,y)\in G\) exactly when \(S_n x\to b y\).
* `domain_iff_bounded` proves \(x\in\operatorname{dom}G\) exactly when
  \(\sup_n\|S_n x\|<\infty\).
* `norm_atTop_of_not_domain` proves \(\|S_n x\|\to+\infty\) at every
  vector outside the domain, even without the comparison estimate.

For the forward direction, pass \(m\to\infty\) on the core before
taking the graph closure. `uniform_graph_bound` gives
\(\|S_n x\|^2\le2(\|b y\|^2+\|x\|^2)\) on \(G\). Applying the same
bound to differences transfers convergence from the core.

For the reverse direction, self-adjointness transfers matrix elements
to a core vector. A bounded weak derivative on the dense core has a
Riesz representative, which `Maximal` places in the closed graph.
Outside the domain, for any prescribed threshold one can therefore
choose a single test vector proving that all sufficiently late norms
exceed it. These are statewise convergence statements, with no
operator-norm bound uniform in \(n\).

## Finite decoding around a physical center

Import `TorusSharpFinite` and open `ADM.Quantum.Sharp.Free`. Let `R : Reading ha k i A L b`, with \(a,k>0\), \(b\ne0\), \(L\) maximal, \(d=kb/2\), and `hx : Scaled L d x y`. Thus \(y\) is the sharp value on \(x\) in physical units. Write \(S_n\) for `sensor ha hk A n`. For every center \(|c|\le kn/2\), `Reading.finite_norm` proves
\[
 \max\{\|S_n x-cx\|,\ \|S_n x-y\|\}
 \ \le\ \|y-cx\|+\frac{k}{2(n+1)}\|x\|.
\]
This is uniform in the state, including superpositions over arbitrary spectators. `Reading.finite_precise` gives the squared bound, and `Reading.finite_centered` replaces \(k/(2(n+1))\) by \(k/2\). `finite_Q` and `finite_P` specialize that last bound to the physical shear meters.

For \(m\ge n\), the exact clamped reading at \(n\) lies between \(c\) and the reading at \(m\). The two distances therefore add to the larger reading's distance to \(c\). The uniform polynomial error at each cutoff bounds both perturbed distances. `Reading.polynomial_compare` transfers a scalar bound \(|p|\le |q|+\delta\) on the smeared meter to \(\|p(A)x\|\le\|q(A)x\|+\delta\|x\|\). It uses positivity on the invariant oscillator fibers and the polynomial inequality
\[
 rs\,p^2\le (r+s)(r q^2+s\delta^2)\qquad(r,s>0),
\]
then optimizes the scalar weights. `Reading.finite_compare` applies this to the two finite resolutions. Sending \(m\) to infinity with `Reading.recovers` proves the stated bound.

The index \(n\) sets the clipping radius and uniform approximation error. The existing polynomial choice uses Weierstrass approximation, so this estimate supplies no degree or computational cost bound. Strong recovery uniformly over semiclassical families still needs control of \(\|y-cx\|\) and a cutoff large enough to contain the centers.

## Finite decoder and tighter bounded meter

Theorems are in `ADM.Quantum.Sharp.Free`. Import `TorusSharpBridge`.
For any positive radius parameter \(a\) and scale \(k\), choose
\[
 n=\Big\lceil\frac{a/4}{k/2}\Big\rceil.
\]
`resolution_le` and `resolution_lt` give \(a/4\le kn/2<a/4+k/2\).
If \(A\) is the bounded physical meter at \(a\), and \(B\) uses the same scale, shear and quadrature at \(a/2\), then `bridge_real` and `bridge_imag` give
\[
 \left\|\frac{k}{2}p_n(A)-B\right\|_{\rm op}\le 2k .
\]
Here \(p_n\) is the pre-existing real decoder polynomial for \(a,k\). `bridge_Q` and `bridge_P` specialize to the physical scales \(k=\sqrt{2h}/\rho\) and \(k=\sqrt{2h}\rho\). The bound is uniform over all normalized neutral states. It requires neither a sharp operator domain nor occupation moments.

### Proof

At spectral coordinate \(t\), the exact decoded reading is the clamp of \(kt/2\) to radius \(kn/2\). Polynomial approximation costs at most \(k/(2(n+1))\). Replacing this radius by \(a/4\) costs at most \(k/2\) by nonexpansion of min and max. The tighter physical meter has precisely this clamped symbol, evaluated at \(t/2\). Smearing over the centered kernel costs at most \(k\), using \(2|x|\le1+x^2\le e^{x^2}\) under the Gaussian integral. `decoded_smear` combines the three errors. `one_bridge` uses the unitary oscillator transform to bound the norm on a single fiber. `Reading.bridge` transfers the norm bound to the entire physical space by self-adjointness and a dense span of common invariant fibers, allowing overlap.

The comparison is with a bounded meter saturating at \(a/4\). It gives no uniform operator-norm approximation to an unbounded observable. To infer an unsaturated value one needs the target to fall inside this smaller interval and control of the tighter detector on the chosen family. The cutoff specifies an approximation tolerance without a polynomial degree bound.
