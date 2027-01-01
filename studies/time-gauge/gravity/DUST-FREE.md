# Completing a filtered Hamiltonian on its entire vector space

The single-seed construction extends to every vector of a complex space
\(W\) once its Hamiltonian \(H\) satisfies a strict growth condition.
This result is algebraic until the choice of an energy measure. The
application to spatially invariant waves must establish the filtration
for their restricted Hamiltonian.

## What replaces the choice of a single seed

In `DustFiltration.lean`, `DustEnergy.Filtration H F` requires increasing
subspaces \(F_n\) with \(F_0=0\), union \(W\), and
\[
  H F_n\subseteq F_{n+1},\qquad
  x,Hx\in F_{n+1}\ \Longrightarrow\ x\in F_n.
\]
Descending from any level containing \(x\) gives
\(H^{-1}(F_{n+1})=F_n\). In particular \(H\) is injective.

Inside each \(F_{n+1}\) take a complement of
\(F_n+(HW\cap F_{n+1})\). The increasing sums of these new pieces
remain disjoint from \(HW\). Their union \(K\) is a complement of
\(HW\) in \(W\). The key generation step, `Filtration.peel`, writes
every \(x\in F_{n+1}\) as \(Hy+z+k\) with \(y,z\in F_n\) and
\(k\in K\). Thus the powers of \(H\) applied to \(K\) span \(W\).

Choose a Hamel basis \((s_i)_{i\in I}\) of \(K\). Let \(P\) invert
\(H\) on its range and kill \(K\), and let \(R\) project onto \(K\)
along \(HW\). The identity \(R P^n H^m k=\delta_{nm} k\) for
\(k\in K\) extracts every coefficient of a finite relation.
`DustTowers.lean` proves that \((H^n s_i)_{(i,n)\in I\times\mathbb N}\)
is a basis, with no countability or finite-dimensionality requirement.
Use `h.towers` for the data or `h.exists_towers` for the existence statement.

## Hilbert space and dynamics

Choose \(a<b<0\) and a nonzero finite atomless Borel measure \(\mu\)
on \([a,b]\), as in `DustEnergy.Band`. The completion and injection are
\[
  \mathcal H=\ell^2\!\left(I;L^2([a,b],\mu)\right),\qquad
  J\!\left(\sum_{i,n}c_{in}H^n s_i\right)_i(E)=\sum_n c_{in}E^n.
\]
`DustRows`, `DustHilbertSum`, and `DustTowerEncoding` implement this as
an outer \(L^2\) space for counting measure. Every nonzero polynomial
is detected by the inner measure. A vector orthogonal to the image
has each component orthogonal to all polynomials, hence zero.
Consequently \(J\) is injective with dense range and
\(\langle Jx,Jy\rangle\) is a positive definite inner product on \(W\).

`DustDiagonal` and `DustTowerEnergy` prove \(JH=AJ\) for multiplication
by energy in every component. This bounded self-adjoint operator is
the unique continuous extension in the chosen norm, and satisfies
\[
  a\|f\|^2\le \operatorname{Re}\langle f,Af\rangle\le b\|f\|^2.
\]
`DustTowerMotion` and `DustTowerSolutions` give the norm-differentiable
unitary group \(U(t)=\exp(-itA)\), the unique strong solution for
every initial vector, and convergence in Hilbert norm of
\[
   U(t)Jx=\sum_{n\ge0}\frac{(-it)^n}{n!}JH^n x .
\]
Every nonzero vector has a nonzero component, so the one-band
separation theorem rules out equal rays at distinct times.

`DustTowerDecay` also proves vanishing transition amplitudes as
\(|t|\to\infty\) whenever the one-band amplitudes decay, including
Lebesgue measure by `Band.lebesgue_decays`. The tower contributions
are bounded by \(\|g_i\|\|f_i\|\), a summable family independent of
time. Even after multiplying by arbitrary unit phases, an evolved
nonzero vector cannot converge back to itself along such a sequence.
This stronger conclusion uses a decay hypothesis beyond atomlessness.

## Scope

The complement, its basis, the interval and the measure are choices.
The argument supplies a family of positive completions and proves
uniqueness of the evolution **within each choice**. The sign bound
is on total energy in that representation. The construction leaves
open the local dust density, which other observables extend with
the required adjoints, and whether physical principles select one norm.
