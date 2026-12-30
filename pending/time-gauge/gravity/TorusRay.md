# Concentration along a neutral coherent ray

**TorusRay** proves **concentration** and the explicit **packet_limit** in
\(\mathrm{ADM.Quantum.AntiWick.Infinite.Ray}\).

Fix a finite set of tensor sites \(S\). The retained complex labels include
the five homogeneous shears and both travelling signs at each selected site.
Write \(D\) for the total number of complex slots. Fix a direction \(z\)
with \(|z_i|=1\) for every retained slot.

Let \(f\) be a bounded measurable real function of those labels. Its
cylindrical extension to all modes must be invariant under all three spatial
translation generators. Assume the joint directional limit
\[
       f(tw)\ \longrightarrow\ L\qquad(t\to+\infty,\ w\to z).
\]
The direction may vary with the radius. Convergence on a single exact line
alone is insufficient for this hypothesis.

For every such \(f\), the **same** sequence of normalized neutral states
satisfies
\[
     \|(T_f^{\rm phys}-L)\psi_n\|\longrightarrow0.
\]
The vectors depend only on \(S,z,n\). They are available before the choice of
\(f\), its bound, or its limit.

## Construction and proof

1. Insert the coherent state at \(\sqrt n\,z\) into the countable Fock
   space, with every other mode in the vacuum. Call the resulting unit
   vector \(x_n\). **insert_inner** proves the exact compression identity
   for finite cylinder symbols on arbitrary pairs of inserted vectors.
   **insert_diagonal** then gives the finite Gaussian law centered at
   \(\sqrt n\,z\).

2. Project orthogonally onto the closed translation-neutral sector using
   \(P\). The occupation with \(n\) quanta in *each* retained slot has
   zero momentum, since the two signs balance. **coefficient_lower**
   and **mass** give
   \[
       1\le [4(n+1)]^D\|P x_n\|^2 .
   \]
   Hence \(\psi_n=P x_n/\|P x_n\|\) exists for every \(n\), including zero.

3. The event \(E=\{|f-L|\ge\varepsilon\}\) is invariant. Its positive
   anti-Wick operator preserves the neutral sector, so the cross terms
   between \(P x_n\) and its orthogonal complement vanish. **prepared_le**
   bounds its probability on \(\psi_n\) by the unprojected probability
   multiplied by \([4(n+1)]^D\).

4. For some \(\delta>0\) and all sufficiently large \(n\), the event
   implies \(\|y-\sqrt n\,z\|\ge\delta\sqrt n\) by **tail_dominates**.
   This ball need not be translation invariant. It is used only *after*
   removing the projection in the preceding bound. **tail_limit** makes
   the Gaussian probability of this complement vanish even after the
   polynomial factor, yielding **missProb_limit**.

5. **deviation** uses the compression bound for a squared multiplier. If
   \(|f|\le C\), then
   \[
     \|(T_f^{\rm phys}-L)\psi_n\|^2
       \le\varepsilon^2+(C+|L|)^2
          \langle\psi_n,T_{\mathbf1_E}^{\rm phys}\psi_n\rangle .
   \]
   Taking the limit for each positive \(\varepsilon\) proves norm
   convergence, stronger than convergence of the expectation alone.

## Scope

The packets have no particle-number cutoff. The projection argument concerns
invariant observables and gives no localization of individual charged labels.
The finite set of modes is fixed in the estimate, whose penalty grows with
\(D\). Passing to a non-cylindrical energy or to a whole time interval
requires additional uniform control. The theorem supplies approximate
eigenstates for directional limits of a continued symbol. It does not show
that these high-amplitude preparations remain in the small classical chart,
that the limit is an exact eigenvalue, or that different times are separated
without further input about the phases of the evolution.
