# The full normal graph over the ADM polynomials

The [cosmological-term ambiguity](COUNTERTERM.md) is one case of a much
larger failure. For this quantization, approximate satisfaction of all the
normal constraints has **no power to select a polynomial input**.

Fix the scalar interaction and \(\Lambda\) throughout. Use the actual complex
polynomials of integrated smooth local densities on the positive metrics
and scalar fields of the three-torus, with the mixed-Hessian ordering
in [the Lorentzian calculation](LORENTZIAN.md). The normal \(H_N\) generates
a local displacement normal to a slice, with lapse \(N\). The tangential
constraints \(D_X\) and \(S_{N,M}\) move points within the slice.

## The result

Write \(I[a]=\operatorname{avg}(a)\) for integration at a configuration.
Given any polynomial \(p\), finitely many local labels \(a_j\), and any
polynomials \(p_j\), there is **one** polynomial sequence \(p_k\) with

\[
 p_k\longrightarrow p,\qquad
 H_Np_k\longrightarrow\sum_j I[N a_j]p_j,\qquad
 D_Xp_k\longrightarrow D_Xp,\qquad S_{N,M}p_k\longrightarrow S_{N,M}p
\]

simultaneously for all fixed smooth \(N,M,X\). Complex linear combinations
of the targets are allowed. Convergence holds at every smooth configuration
and in every sampled \(L^2\) where all test polynomials belong to \(L^2\).
Both assertions include every finite ordered list of fixed smooth
configuration derivatives. The sequence is independent of the sampling
measure. There is no uniformity claim over derivatives or lapses varying
with \(k\). See [arbitrary_graph and polynomial_jets](GraphCollapse.lean)
and [the convergence class](HJJetLimits.lean).

* With all normal outputs set to zero, imposing the tangential equations
  in the same pointwise derivative limit selects **exactly** the common
  kernel of the \(D_X\). The exact unsmeared family of polynomial equations
  \(H_Np=0\) for all \(N\) has only the zero polynomial. Even the constant
  wave passes all the limiting tests and fails each nonzero exact normal
  equation. The necessary condition follows because the first configuration
  derivative determines every shift at a fixed metric. See
  [approximate_iff and seed_gap](GraphCriterion.lean).
* On **any finite-dimensional space of lapses**, one can prescribe any
  real-linear response with values in the polynomial domain. The Gram form
  \(\operatorname{avg}(NM)\) identifies that space with its dual. Each
  dual coordinate is realized by a configuration-independent local field
  \(a_j\). Thus every fixed nonzero lapse permits arbitrary input and output
  independently, even when the lapse has zeros or changes sign. See
  [finite_graph and full_graph](GraphFinite.lean).
* For one such lapse the norm closure of the sampled graph equals the
  **entire product** of the closed sampled polynomial space with itself.
  The result persists after adding any fixed operator that preserves the
  convergence class. It includes all finite sums and compositions of local
  configuration vector fields and polynomial multipliers. In particular a
  fixed first-order drift or potential cannot restore closability. A test
  functional continuous along those sequences that annihilates all outputs
  must vanish. More generally, if both \(\ell\) and its transpose action
  \(\ell\circ(H_N+A)\) are continuous along the sequences, both are constant.
  This rules out every nonzero linear example without a positivity hypothesis.
  See [closure_graph and no_transpose](GraphAdjoint.lean).

The last statement concerns the polynomial **test** domain. In particular
it leaves open distributions singular enough to fail this continuity test,
and it is compatible with a different answer after imposing spatial
invariance on the **approximants**. The construction uses external spatial
weights. Their shift residuals tend to zero for a spatially invariant limit,
but they need not vanish at finite \(k\).

## Why the metric alone supplies the oscillations

Let \(v=\sqrt{\det q}\), \(w=1/v\). The initial pair of atoms is
\(I[s_k f v] I[s_k h B]\), where \(s_k=\sin(kx^0)\), \(f,h\) are fixed
weights and \(B\) is local. Multiply this pair by an arbitrary fixed
polynomial. The pair tends to zero. Its first commutators with the kinetic
operator on a fixed polynomial also disappear after the product rule.
The surviving contraction acting on this polynomial is multiplication by

\[
 -2 I\left[s_k h\,T_B\!\left(-\tfrac14 N s_k f\right)\right],
 \qquad T_B(r)=dB[(r q,0)].
\]

The coefficient comes from the exact
[volume symbol](ADMVolumeSymbol.lean). [GraphSymbol](GraphSymbol.lean)
and [GraphPair](GraphPair.lean) compute the mixed contraction and move the
single variations onto fixed local labels before estimating them.
The large spatial derivatives of \(s_k\) cannot simply be dropped.

Define \((\delta T)(r)=\cos x^0\,T(\sin x^0\,r)-\sin x^0\,T(\cos x^0\,r)\).
Use signed pairs of fixed weights to implement this operation **before**
passing to the limit. Multiplication is killed in one step. Each step
lowers the spatial differential order, and
\(\delta^n\partial_0^n=n!\,\mathrm{id}\) globally on the torus.
The finite expression syntax supplies a uniform finite bound on that
order even on inhomogeneous backgrounds. See
[GraphOrder](GraphOrder.lean) and [GraphPrincipal](GraphPrincipal.lean).

For the desired \(a\), put \(b=-4wa/3\). Take \(n\) with \(\delta^n T_b=0\)
and \(B=(\partial_0^n v)b\). Since \(T_v(r)=3vr/2\), applying the signed
combination \(n\) times with final \(f=h=1\) leaves exactly

\[
 -2 I\!\left[s_k b\,n!\,\frac32v\left(-\frac14 N s_k\right)\right]
 =-n!\,I[s_k^2 N a]\ \longrightarrow\ -\frac{n!}{2}I[N a].
\]

[GraphExtract](GraphExtract.lean) rescales this nonzero coefficient.
A finite sum supplies an arbitrary local output over zero. At a fixed
polynomial the original normal output is itself of this local form, so
one can subtract it and add the desired output. The oscillatory direction
changes only \(q\). The theorem is formulated on the common Einstein–scalar
domain and permits the target itself to depend on matter.

A closed physical operator would need some additional control of the
two-point variation as the points coincide, a different domain, or a
different operator prescription. The algebraic commutator identities
alone do not supply that control.
