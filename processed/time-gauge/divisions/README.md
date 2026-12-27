# How many divisions keep a clock free of interaction?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**Riakhovskiy's count is now checked in Lean.** Take a constraint that is a clock energy plus an energy of the rest, with no dial. The divisions into clock and rest that keep it of that form, with the same spectra for the two parts, are told apart by the Schmidt coefficients in each block of the physical space. These numbers fill a set of dimension

$$(B-1)+\sum_e\big(\min(m_e,n_{-e})-1\big).$$

Here $m_e$ clock levels have energy $e$, $n_{-e}$ levels of the rest have energy $-e$, and $B$ counts the energies $e$ that have both. The statement and the route of the proof are Riakhovskiy's, [Zenodo record 24421506](https://zenodo.org/records/24421506). This note adds the formal proof and nothing to the physics. One theorem, [Divisions](Divisions.lean) `classification`, states the result whole: for a physical vector of length one, the admissible divisions up to equivalence correspond one to one to the labels. They are all equivalent exactly when the number above is zero ([Unique](Unique.lean) `unique_iff`). Both hold for any Hermitian energies of clock and rest ([General](General.lean) `classification`, `unique_iff`).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The statement

The clock has the energy operator $H_c$, the rest has $H_r$, and the constraint is $C=H_c\otimes 1+1\otimes H_r$. A vector is physical if $C$ sends it to zero. Clock levels of energy $e$ pair with levels of the rest of energy $-e$, and a physical vector is a sum over $e$ of vectors of these blocks. The vector of block $e$ is a matrix of coefficients with $m_e$ rows and $n_{-e}$ columns.

Another division is the first one moved by a unitary $W$. Riakhovskiy calls it admissible if $C$ is again a clock part plus a part of the rest, with the spectra of $H_c$ and $H_r$. The argument has three steps.

1. **Which divisions.** The admissible divisions are those moved by a unitary $M$ that commutes with $C$, up to separate changes of basis of clock and rest. Describing the physical vector $\Omega$ in the division moved by $M$ is describing $M^\dagger\Omega$ in the first one. Every physical vector of length one arises in this way.
2. **Which of them differ.** Two divisions are the same for physics if a unitary on the clock times a unitary on the rest, commuting with $C$, exchanges the two vectors. Such a unitary acts on block $e$ by a unitary on its rows and a unitary on its columns. Two vectors are exchanged exactly when every block has the same Schmidt coefficients.
3. **How many numbers.** Block $e$ has $r_e=\min(m_e,n_{-e})$ Schmidt coefficients. Their squares, over all blocks, add to one and are otherwise free.

## Results

| Statement | Lean |
|---|---|
| If the constraint, seen from the division moved by $W$, is $g\otimes1+1\otimes h$ with $g$, $h$ Hermitian and of the spectra of $H_c$, $H_r$, then $W=M\,(u\otimes v)$ with $u$, $v$ unitary and $M$ a unitary that commutes with $C$. | [Splits](Splits.lean) `admissible` |
| A unitary that commutes with $C$ leaves $C$ as it is. | `admissible_of_commutes` |
| For unitary $u$ and $v$, $u\otimes v$ commutes with $C$ exactly when $u$ commutes with $H_c$ and $v$ with $H_r$. | `product_iff` |
| For energies that are diagonal, a unitary that commutes with $C$ carries any physical vector of length one to any other. | `reach`, `reach_pairs` |
| On the matrix of coefficients $\Psi$, $u\otimes v$ acts as $u\,\Psi\,v^{T}$ and $C$ as $H_c\Psi+\Psi H_r^{T}$. | `coefficients`, `constraint_coefficients` |
| With levels grouped by energy, the physical vectors are the matrices of coefficients made of blocks. | [Kernel](Kernel.lean) `physical_iff` |
| A change of basis of one part commutes with its energy exactly when it is made of blocks. It is unitary exactly when every block is. | `commutes_iff`, `unitary_blocks` |
| Unitaries on clock and on rest that commute with the two energies exchange two physical vectors exactly when, in every block, the two differ by a unitary on either side. | `local_iff` |
| The squared length of a physical vector is the sum of the weights of its blocks. | `length` |
| If $AA^\dagger=BB^\dagger$ then $A=BV$ for a unitary $V$. | [Gram](Gram.lean) `right` |
| Two vectors of a block differ by a unitary on either side exactly when $AA^\dagger$ and $BB^\dagger$ have the same characteristic polynomial. | [Schmidt](Schmidt.lean) `same_iff` |
| Every vector of a block is carried by such unitaries to a diagonal form with $\min(m,n)$ squared coefficients, nonnegative and from the largest down. The form is unique. | `normal`, `diag_injective` |
| Such unitaries keep the weight of a block, and the weight is the sum of the squared coefficients. | `weight_eq`, `diag_weight` |
| Every physical vector of length one has exactly one label. Every label belongs to such a vector. Two vectors are exchanged block by block exactly when their labels agree. | [Orbits](Orbits.lean) `label`, `model_normalized`, `same_iff_label` |
| The labels span a flat set of dimension $\sum_e r_e-1$. | [Family](Family.lean) `dimension` |
| **That number is $(B-1)+\sum_e(r_e-1)$.** | `count`, [Orbits](Orbits.lean) `count` |
| With two or more blocks that are not empty it is at least one. For two blocks of one level each it is one. | `count_pos`, [Family](Family.lean) `two_levels` |
| Every admissible division has a label. A division with a label is admissible. | [Divisions](Divisions.lean) `has_label`, `admissible_of_label` |
| Equivalent divisions have the same label, and divisions with the same label are equivalent. | `label_eq`, `equivalent_of_label` |
| Every label belongs to an admissible division. | `label_reached` |
| **For a physical vector of length one: every admissible division has exactly one label, two divisions are equivalent exactly when their labels agree, every label belongs to a division, and the labels span a flat set of dimension $(B-1)+\sum_e(r_e-1)$.** | `classification` |
| The relation between divisions is reflexive, symmetric and transitive. A division moved by separate changes of basis of clock and rest is equivalent to the division before the move. | [Unique](Unique.lean) `refl`, `symm`, `trans`, `product` |
| Two divisions moved by symmetries $M_1$ and $M_2$ of the constraint are equivalent exactly when a unitary of the clock times a unitary of the rest, each commuting with its own energy, carries $M_1^\dagger\Omega$ to $M_2^\dagger\Omega$ times a phase. | `orbit_iff` |
| **All admissible divisions are equivalent exactly when the count is zero.** With a count of one or more, and so with two shared energies, two admissible divisions are not equivalent. | `unique_iff`, `ambiguous`, `two_blocks` |
| The count is zero exactly when clock and rest share one energy at most and one of the two has a single level there. | `count_zero_iff` |
| For a physical vector, the state of the rest when the clock is found at the reading $t$ is its state at reading zero moved by the energy of the rest for the time $t$. | [Change](Change.lean) `schrodinger` |
| **That state changes, as a ray, for some state of the clock and some reading exactly when two energies carry weight.** With a single energy it only gains a phase. | `changes_iff`, `changes`, `frozen` |
| **If the rest changes relative to the clock, two admissible divisions are not equivalent.** | `ambiguous` |
| Seen from a division with the label $s$, the rest changes exactly when two energies have coefficients that are not all zero. Every sharing of the weight among the shared energies is a label. | `label_changes_iff`, `spike_mem` |
| Seen from some admissible division nothing changes. With two shared energies the rest changes seen from another. | `still`, `moving` |
| The product of the state of the rest at reading zero with its state at the reading $t$ is $\sum_q e^{i\varepsilon_q t}\,\lvert\psi_0(q)\rvert^2$, where level $q$ of the rest has the energy $-\varepsilon_q$. | `overlap` |
| With one level at each of two energies, every physical vector of length one has an admissible division for each share $w$ of the weight from 0 to 1, and no two of these are equivalent. | [Example](Example.lean) `family` |
| Seen from the division with the share $w$, with the clock in the sum of its two levels, the rest is found again in its first state at the reading $t$ with probability $1-4w(1-w)\sin^2(t/2)$. | `returns`, `unit`, `unit_at`, `at_pi` |
| A unitary change of basis of the clock and one of the rest, between any finite sets of levels, carries the constraint to the constraint of the two energies in the new bases. It carries admissible divisions to admissible divisions and equivalent divisions to equivalent ones. | [General](General.lean) `move_constraint`, `admissible_move`, `equivalent_move` |
| A Hermitian matrix, in the basis of its eigenvectors grouped by eigenvalue, is the energy with levels grouped by energy. | `basis_diagonal`, `diagonalize` |
| **For any Hermitian energies of clock and rest and a physical vector of length one, a map gives every admissible division a label. Two admissible divisions are equivalent exactly when their labels agree. Every label is the label of an admissible division. The labels span a flat set of dimension $(B-1)+\sum_e(r_e-1)$, where $m_e$ and $n_{-e}$ are the multiplicities of $e$ and $-e$ among the eigenvalues of the two energies.** | `classification`, `clock_eq`, `rest_eq` |
| For any Hermitian energies, all admissible divisions are equivalent exactly when the count is zero. | `unique_iff` |
| In the example with two levels, let the vector have the same amplitude at the two energies. The first division and the division moved by the exchange of the two energies show the same vector and are equivalent. No unitary that is a clock part times a part of the rest carries the one to the other. | [Reading](Reading.lean) `differ`, `not_literal`, `equal` |
| The unitary matrices on a finite set of levels form a compact set, and so do the labels. The pairs of an admissible division and its label form a compact set. | [Near](Near.lean) `unitary_compact`, `labels_compact`, `graph_compact` |
| Any map that gives every admissible division its label is continuous on the admissible divisions. | `label_continuous` |
| **The classes of equivalent admissible divisions, with the topology they get from the matrices that move the first division, are homeomorphic to the set of labels. The homeomorphism sends each class to the label of its divisions.** | `homeomorphic` |

## What the count measures

A **label** lists, for each block, the squares of its Schmidt coefficients from the largest down. They are nonnegative and all of them together add to one. In Riakhovskiy's terms the label of block $e$ is the weight $w_e$ times the squared Schmidt coefficients of the normalized $\psi_e$. By [Divisions](Divisions.lean) `classification`, the divisions that differ correspond one to one to the labels.

The labels form a polytope. Its dimension is that of the smallest flat set that contains it, which is $\sum_e r_e-1$. A block that is not empty contributes $1+(r_e-1)$ to the sum, and that gives $(B-1)+\sum_e(r_e-1)$. Riakhovskiy states the count for a generic vector. In this form no such condition is needed, because the number is the dimension of the whole set of labels.

To show the dimension, [Family](Family.lean) takes one label with every coefficient positive and every step down strict. From it one can move a little in any direction whose entries add to zero and still have a label (`ker_le`). Differences of labels add to zero (`span_le`). So the directions spanned by the labels are exactly those that add to zero, one fewer than the number of coefficients.

## The joined theorem

The steps are about two kinds of objects. [Splits](Splits.lean) is about operators on pairs of levels. [Kernel](Kernel.lean) and [Orbits](Orbits.lean) are about matrices of coefficients. [Divisions](Divisions.lean) joins them. The clock has $m_e$ levels of energy $\varepsilon_e$ and the rest has $n_e$ levels of energy $-\varepsilon_e$, for distinct numbers $\varepsilon_e$, and $\Omega$ is a physical vector of length one. Three definitions state the result.

- **Admissible.** A unitary $W$ is admissible if $W^\dagger CW=g\otimes1+1\otimes h$ for Hermitian $g$ and $h$ with the characteristic polynomials of $H_c$ and $H_r$. This is Riakhovskiy's condition.
- **The label of a division.** $W$ has the label $s$ if $W=M\,(u\otimes v)$, with $u$ and $v$ unitary and $M$ a unitary that commutes with $C$, and $M$ carries the vector with label $s$ to $\Omega$. Seen from the division, $\Omega$ is $W^\dagger\Omega$, and that is the vector with label $s$ after the changes of basis $u^\dagger$ and $v^\dagger$ of clock and rest.
- **Equivalent.** $W_1$ and $W_2$ are equivalent for $\Omega$ if a unitary $U$ commutes with $C$, sends $\Omega$ to itself times a phase, and carries the first division to the second. The last condition is $UW_1=W_2\,(u\otimes v)$ for unitary $u$ and $v$: $U$ takes the clock of the first division to the clock of the second, and the rest to the rest.

> **`classification`.** Every admissible division has exactly one label. Two divisions are equivalent exactly when their labels agree. Every label belongs to an admissible division. The labels span a flat set of dimension $(B-1)+\sum_e(r_e-1)$.

Riakhovskiy states the equivalence as "unitaries preserving $C$, $\tau_0$ and $\Omega$ up to a phase", and the proof says that "the inequivalent splits correspond to orbits of unit vectors" of the physical space under the unitaries of clock and rest that commute with $C$. Those are the vectors $M^\dagger\Omega$ in the first division. The definition here speaks of the two divisions themselves. It is this note's reading of the source. [Unique](Unique.lean) `orbit_iff` shows that it gives the classes of the source's proof. Let two divisions be moved by symmetries $M_1$ and $M_2$ of the constraint. They are equivalent exactly when a unitary of the clock times a unitary of the rest, each commuting with its own energy, carries $M_1^\dagger\Omega$ to $M_2^\dagger\Omega$ times a phase. The relation is reflexive, symmetric and transitive (`refl`, `symm`, `trans`).

Read word for word, the source's phrase could also ask that the unitary keep the first division, which is to say that it be a product. That reading does not give the classes of the source's proof. [Reading](Reading.lean) shows it in the example with two levels. Let $\Omega$ have the same amplitude at the two energies, and let the exchange swap the two physical pairs of levels. The exchange commutes with the constraint and keeps $\Omega$ (`exchange_commutes`, `exchange_keeps`). Seen from the first division and from the division moved by the exchange, $\Omega$ is the same vector, so the source's proof, which counts vectors, counts the two divisions once. They are equivalent in the reading taken here. No unitary of the clock times a unitary of the rest carries the one to the other, so the other reading keeps them apart (`differ`, `not_literal`). The other reading is the stricter of the two (`literal_equivalent`).

The other reading also gives another count. Take the same example and a vector with weight on both energies. The unitaries that commute with the constraint have six dimensions and the products among them three. The products that keep the vector up to a phase act as a number on each eigenspace of the constraint, so they identify nothing further. That leaves a family of three dimensions, where the source counts one. This paragraph is argued by hand.

The proof only puts earlier statements together. By `admissible`, $W=M\,(u\otimes v)$. The vector $M^\dagger\Omega$ is physical and of length one, so it is made of blocks (`physical_iff`) and has a label (`label`). By `local_iff` the unitaries of the blocks are a unitary of the clock and one of the rest, and these go into $M$. If $U$ makes two divisions equivalent, $M_2^\dagger UM_1$ is a unitary of the clock times one of the rest and commutes with $C$. By `product_iff` each factor commutes with its own energy, so it acts block by block and keeps the label. For the third part, `reach_pairs` gives a symmetry that carries the vector with a given label to $\Omega$.

## Any Hermitian energies

[Divisions](Divisions.lean) takes the two energies diagonal, with levels grouped by energy. [General](General.lean) removes that condition. The clock energy $H_c$ and the energy $H_r$ of the rest are any Hermitian matrices on any finite sets of levels.

The energies $e$ are the eigenvalues of $H_c$, together with those of $H_r$ with the sign reversed. The number $m_e$ is the multiplicity of $e$ among the eigenvalues of $H_c$ (`clock_eq`), and $n_{-e}$ that of $-e$ among the eigenvalues of $H_r$ (`rest_eq`). Admissible and equivalent are defined as before, with $H_c$ and $H_r$ in place of the diagonal energies (`admissible_iff`, `equivalent_iff`).

> **`classification`.** Let $H_c$ and $H_r$ be Hermitian and $\Omega$ a physical vector of length one. There is a map from divisions to labels with these properties. Every admissible division gets a label. Two admissible divisions are equivalent exactly when they get the same label. Every label is the label of an admissible division. The labels span a flat set of dimension $(B-1)+\sum_e(\min(m_e,n_{-e})-1)$.

So the admissible divisions up to equivalence correspond one to one to the labels, whatever the Hermitian energies. They are all equivalent exactly when the count is zero (`unique_iff`).

The proof is a change of basis. Mathlib's spectral theorem gives each energy a unitary matrix of eigenvectors. Grouping the eigenvectors by eigenvalue gives a matrix $A$ from the levels of the clock to the grouped levels with $A^\dagger H_cA$ diagonal (`basis_diagonal`), and a matrix $B$ for the rest. The map $X\mapsto(A\otimes B)^\dagger X\,(A\otimes B)$ keeps products of operators, unitaries, operators that are a clock part times a part of the rest, and characteristic polynomials. So it carries admissible divisions to admissible divisions and equivalent ones to equivalent ones, and so does its inverse (`admissible_move`, `equivalent_move`). The theorem for grouped levels then gives the theorem here.

The theorem says that such a map exists. That the label of a division does not depend on the eigenvectors chosen is not stated. The statements about change in the next section stay with diagonal energies.

## Divisions near one another

The count is the dimension of the flat set that the labels span. For it to be the dimension of the family of divisions, the labels must also sit among the divisions as they sit in that flat set. [Near](Near.lean) proves this, for diagonal energies with levels grouped by energy and a physical vector $\Omega$ of length one.

A division is the first one moved by a unitary $W$, so the admissible divisions are a set of matrices. Two of them are near one another when the entries of their matrices are.

> **`label_continuous`.** Any map that gives every admissible division its label is continuous on the admissible divisions.

> **`homeomorphic`.** Put the equivalent divisions into classes. A set of classes is open when the divisions in them form an open set of admissible divisions. The map that sends a class to its label is a homeomorphism from the classes onto the set of labels.

So divisions near one another have labels near one another. In the other direction, a set of labels is open exactly when the divisions with those labels form an open set. The family of divisions up to equivalence is the set of labels as a space, and not only as a set.

The proof uses compactness. The entries of a unitary matrix are at most one in size, so the unitary matrices form a closed and bounded set (`unitary_compact`). A division $W$ has the label $s$ when $W=M(u\otimes v)$ for a symmetry $M$ of the constraint with $M\Omega_s=\Omega$, where $\Omega_s$ is the vector with label $s$. The lists $(s,M,u,v)$ with these properties form a closed subset of a compact set, and the pairs $(W,s)$ are its image under a continuous map, so they form a compact set (`graph_compact`). A function whose graph is compact is continuous (`continuous_of_graph`). The admissible divisions form a compact set as well (`admissible_compact`), and a continuous one-to-one map from a compact space onto a Hausdorff space is a homeomorphism.

The set of labels is cut out of its flat set by the conditions that the coefficients of each block do not increase and are not negative. That such a set has the dimension of its flat set as a space is standard and is not restated. The proof of `ker_le` in [Family](Family.lean) shows that from one label a small step in any direction of the flat set stays among the labels.

## When the rest changes

Riakhovskiy remarks that the state of the rest at a clock reading "evolves non-trivially only if at least two blocks are populated", and that the count is at least one "whenever the conditional dynamics is non-trivial". [Change](Change.lean) states and proves both.

Take a state $\varphi$ of the clock. At the reading $t$ the clock is in $\varphi_t=e^{-iH_ct}\varphi$. Given that the clock is found there, the state of the rest has the components $\psi_t(q)=\sum_p\overline{\varphi_t(p)}\,\Omega(p,q)$. It is not brought to length one. The rest **changes relative to the clock** if, for some $\varphi$ and some $t$, the state $\psi_t$ is not a number times $\psi_0$.

- **`schrodinger`.** For a physical vector, $\psi_t=e^{-iH_rt}\psi_0$. This is the mechanism of Page and Wootters.
- **`changes_iff`.** The rest changes exactly when two energies carry weight in $\Omega$. With one energy, $\psi_t$ is $\psi_0$ times a phase (`frozen`). With two, put the clock in a sum of one level of each and wait until the two phases differ by a half turn (`changes`).
- **`ambiguous`.** Two energies with weight are two shared energies. The count is then at least one, and by `unique_iff` two admissible divisions are not equivalent. So a clock without interaction leaves the division open wherever anything changes at all. This is the claim in the title of Riakhovskiy's note.
- **`still`, `moving`.** Whether the rest changes depends on the division. Seen from the division moved by $M$ the vector is $M^\dagger\Omega$. For every physical vector of length one, some symmetry $M$ of the constraint gives a vector with all its weight at one energy, and nothing changes. With two shared energies another gives a vector with half the weight at each, and the rest changes. The label of the division decides which (`label_changes_iff`).

Two steps are by hand. Lean defines the moved state by the phase $e^{-i\varepsilon t}$ on each level of energy $\varepsilon$. That this is the exponential of the diagonal energy is not restated, because the compiled Mathlib used here lacks the matrix exponential. And that the division moved by $M$ sees the vector $M^\dagger\Omega$ is step 1 of the source's argument.

## Where the proof departs from the source

Riakhovskiy's proof refers to the Schmidt decomposition of each block. The Mathlib used here has the spectral theorem for Hermitian matrices and no singular value decomposition. Two facts take its place.

- If $AA^\dagger=BB^\dagger$ then $A=BV$ for a unitary $V$. The maps $x\mapsto A^\dagger x$ and $x\mapsto B^\dagger x$ give every vector the same length. So one is the other followed by a map that keeps lengths on the range, and such a map extends to a unitary of the whole space.
- Hermitian matrices with the same characteristic polynomial differ by a unitary change of basis. Mathlib lists eigenvalues from the largest down, so equal polynomials give equal lists.

If $AA^\dagger$ and $BB^\dagger$ have the same characteristic polynomial, the second fact gives $BB^\dagger=(UA)(UA)^\dagger$ and the first gives $B=UAV$. The diagonal form takes the eigenvalues of $AA^\dagger$ when the block has no more rows than columns and those of $A^\dagger A$ otherwise.

The first fact also gives step 1. Put the two physical vectors beside the basis vectors that lie outside the physical space. The two arrangements have the same products, so a unitary carries one to the other. It fixes the basis vectors outside the physical space and so commutes with the constraint (`reach`).

## The example with two levels

Give the clock the levels $0$ and $1$ and the rest the levels $0$ and $-1$. The blocks are $|00\rangle$ and $|11\rangle$ with one level each, so $B=2$, $r_e=1$ and the count is one. A label is a pair of shares $(w,\,1-w)$ of the weight. [Example](Example.lean) takes this case through the theorems.

- **A line of divisions (`family`).** Every physical vector of length one has an admissible division with the label $(w,\,1-w)$ for each $w$ from 0 to 1. Two of them are equivalent only if their shares agree.
- **Whether the rest changes (`changes_iff`).** Seen from the division with the share $w$, the rest changes relative to the clock exactly when $w$ is neither 0 nor 1.
- **What the share does (`returns`).** Put the clock in the sum of its two levels. Seen from the division with the share $w$, the state of the rest has length one at every reading (`unit`, `unit_at`). The rest is found in its first state again at the reading $t$ with probability $1-4w(1-w)\sin^2(t/2)$. At $t=\pi$ this is $1-4w(1-w)$ (`at_pi`).

The last formula is the one in Riakhovskiy's note, and it gives the three rows of the table there: 0 for equal shares, $\tfrac12$ for the shares $\cos^2(\pi/8)$ and $\sin^2(\pi/8)$, and 1 when one energy has all the weight. So the share can be read off a history, and divisions with different shares give different histories.

The [spectrum](../spectrum/README.md) note has the same example with other numbers. The vector $\tfrac35|00\rangle+\tfrac45|11\rangle$ has the label $(9/25,\,16/25)$ and $|00\rangle$ has $(1,0)$. The unitary of [Commutant](../spectrum/Commutant.lean) `freezes` carries the first to the second and commutes with the constraint, so it is a change of division. By `weight_eq` no symmetry that respects the division changes a weight, in line with `not_local`. That file uses other index types than the files here, and the two are joined by hand: for the first vector the first division has the share $9/25$ and the division moved by the inverse of that unitary has the share $1$.

## Checks

[check.py](check.py) uses fractions only.

- For the 16 block shapes up to four by four, the symmetries move a typical vector in $2mn-\min(m,n)$ real directions. This is a second route to the count. The unit vectors of all blocks have $2\sum_e m_en_{-e}-1$ real dimensions, and taking away the directions along the orbits leaves $(B-1)+\sum_e(r_e-1)$ in all 819 lists of up to three blocks.
- For 84 polytopes of labels the corners are affinely independent, so the dimension is the count.
- 27 random vectors keep the traces of all powers of $AA^\dagger$ when moved by exact unitaries, and 9 diagonal vectors moved in the same way give back their coefficients.
- The two labels of the example differ.

## What this does and does not show

- It confirms Lemma 1 and Proposition 1 of Riakhovskiy's note in the forms of the table. The note is a preprint on Zenodo and is not peer reviewed. The check covers its mathematics for two parts in finite dimension, which is the case the note treats.
- One theorem, `classification`, says that divisions up to equivalence correspond to labels. It joins the rows about operators on pairs of levels with the rows about matrices of coefficients. It holds for every physical vector of length one, with no condition that the vector be generic. All admissible divisions are equivalent exactly when the count is zero (`unique_iff`).
- Which divisions count as the same is this note's reading of one phrase of the source. `orbit_iff` shows that the reading agrees with the orbits named in the source's proof. [Reading](Reading.lean) `differ` gives two divisions that the source's proof counts once and that the other reading of the phrase keeps apart. That the other reading gives a family of three dimensions in the example is argued by hand.
- [General](General.lean) `classification` and `unique_iff` hold for any Hermitian energies on any finite sets of levels. The step from energies that are diagonal, by the spectral theorem, is proved there. The statements about change in [Change](Change.lean) and the [example](Example.lean) are for diagonal energies, because the state of the clock at a reading is defined by phases on levels of fixed energy.
- The dimension is that of the flat set spanned by the labels. The classes of divisions are homeomorphic to the set of labels ([Near](Near.lean) `homeomorphic`). That the set of labels has, as a space, the dimension of its flat set is standard and is not restated. The check script counts the directions along a typical orbit, and the two agree. `homeomorphic` and `label_continuous` are for diagonal energies and are not carried to any Hermitian energies.
- Riakhovskiy's remark is proved in [Change](Change.lean): the rest changes relative to the clock exactly when two energies carry weight, and then the division is not unique. The state of the clock at a reading is defined there by phases on levels of fixed energy. That this is the exponential of the energy is not restated.
- The spectra of the two parts are held fixed, as in the source. The [spectrum](../spectrum/README.md) note has six levels that split into clock and rest in two ways with different spectra (`two_ways`). Such divisions are not counted.
- No dial is given here. With a dial whose readings the clock energy connects, a frame that keeps the dial and the form of the constraint is a change on the clock times one change on the rest. That is the [uniqueness theorem](../rigidity/README.md). Such a frame leaves the division where it is ([Unique](Unique.lean) `product`), so the family of this note does not arise. Riakhovskiy lists fixing the meaning of the clock's observables as one way to remove the freedom.

## Files

| File | Contents |
|---|---|
| [Divisions.lean](Divisions.lean) | 17 audited declarations. The joined theorem: divisions up to equivalence are the labels. Imports Splits and Kernel. |
| [Reading.lean](Reading.lean) | 17 audited declarations. The other reading of the source's phrase, and two divisions of the example that tell the two readings apart. Imports Example. |
| [Near.lean](Near.lean) | 11 audited declarations. Compactness of the unitary matrices, of the labels and of the admissible divisions, continuity of the label, and the homeomorphism from classes of divisions to labels. Imports Unique. |
| [General.lean](General.lean) | 25 audited declarations. Any Hermitian energies: the change of basis to grouped levels, the classification and the criterion for uniqueness. Imports Unique. |
| [Example.lean](Example.lean) | 15 audited declarations. The example with two levels as an instance: a line of divisions, and the probability to return. Imports Change. |
| [Change.lean](Change.lean) | 20 audited declarations. When the rest changes relative to the clock, and that the division is then not unique. Imports Unique. |
| [Unique.lean](Unique.lean) | 11 audited declarations. When the division is unique, and that the classes are the orbits of the source. Imports Divisions. |
| [Splits.lean](Splits.lean) | 9 audited declarations. Which divisions keep the constraint, and that their unitaries reach every physical vector. Imports Gram. |
| [Kernel.lean](Kernel.lean) | 8 audited declarations. From the constraint to blocks. Imports Orbits. |
| [Gram.lean](Gram.lean) | 5 audited declarations. Equal products $AA^\dagger$ differ by a unitary. |
| [Schmidt.lean](Schmidt.lean) | 13 audited declarations. One block: invariants, diagonal form, weights. Imports Gram. |
| [Orbits.lean](Orbits.lean) | 8 audited declarations. All blocks: one label for each vector, and the count. Imports Schmidt and Family. |
| [Family.lean](Family.lean) | 10 audited declarations. The dimension of the set of labels. |
| [check.py](check.py) | Exact checks: directions along orbits, corners of the polytope, invariants under exact unitaries, the example. |

## Source

Riakhovskiy, "Non-interacting clocks do not remove the clock ambiguity in finite Page–Wootters models", [Zenodo record 24421506](https://zenodo.org/records/24421506), 21 November 2026. Five pages, read in full. Zenodo spells the author's name Ryakhovsky.
