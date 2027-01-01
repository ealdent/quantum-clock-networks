# What fixes a quadratic implementer

Import `TorusQuadraticImplement`. The results live in
`ADM.Quantum.Osgood.Quadratic.Implement` on the full occupation Hilbert space,
with a final restriction to translation-neutral states.

## Result

Fix the finite active set \(A\), real parameters \(s,c\) with \(c\ne0\), and
ordered times \(r,t\). `Rows s c A r t U` asks a unitary to preserve the
domain of total number and implement only the annihilation rows
\[
 a_{i,b}U x =
 U\bigl(\mathrm{transferA}(k,r,t)a_{i,b} x+
        \mathrm{transferB}(k,r,t)a^\dagger_{i,!b}x\bigr),
 \qquad k=\mathrm{gain}(s,c,i),\quad i\in A.
\]
For other slots, including homogeneous shear, the row is \(a_j U x=U a_j x\).
The equations are required on `regular`, equivalently square summability of
\((1+|\mu|)x_\mu\). No inverse-domain condition is placed on the candidate.

`propagate_rows` checks this for the actual number-cutoff limit, using
`TorusQuadraticAction`. `Rows.phase` proves that every candidate is this
limit times one unit scalar, common to all input vectors. `Rows.neutral_iff`
and `Rows.physical_matrix` give preservation of neutrality and exact equality
of all matrix elements of bounded physical observables, including all Born
probabilities. The phase may depend on the times and the active set. This
argument fixes the ray action for finite active sets. It does not fix a
phase convention or prove an infinite-mode implementability criterion.

## Proof and reusable pieces

* `Weak B i` tests both ladder relations against occupation kets. It never
  applies an unbounded ladder to the image under \(B\). `Weak.entries`
  solves the recursion in a single slot. Off-diagonal number blocks vanish
  by descending to a vacuum entry. Diagonal blocks all reduce to the same
  vacuum block. `Weak.fixes` then commutes \(B\) with every matrix unit in
  the slot. `supported` covers orthogonal compression. `restriction` proves
  the stronger `Quadratic.Supported` for actual restrictions.
* `scalar` combines this with `SlotAlgebra.commute` to commute with every
  bounded operator. Testing a rank-one map out of the vacuum gives the
  scalar explicitly. `phase` gives the strong unitary version.
* `same_weak` compares any bounded candidate with a unitary reference
  whose inverse takes occupation kets to regular vectors. Both weak
  transformed rows suffice. `same_action` and `same_rows` compare strong
  unitary implementations with arbitrary common coefficients.
* `same_matrix` needs only annihilation matrix elements on the regular
  domain. Adjoint pairing recovers the creation equations, and the
  candidate times inverse reference satisfies the weak tests.
  `relative_matrix` gives the same comparison for one slot.
  `physical_supported` provides support for every pair of times directly
  from the exact spectator rows, without a clock-window hypothesis.
