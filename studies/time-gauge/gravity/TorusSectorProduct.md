# Multiplication of supported observables

Import `TorusSectorProduct` and open `ADM.Quantum.AntiWick.Infinite.Packet.Sector`.
Let \(K\) be compact in the product topology on labels and let \(\psi_h\) be a
translation-neutral family with `hp : Supported K ψ`. For any bounded continuous
translation-invariant real tests \(F,G\), write \(T_h(F)\) for `F.op h`.
With `hk : IsCompact K`, **`hp.product hk F G`** proves
\[
  \left\|T_h(F)T_h(G)\psi_h-T_h(FG)\psi_h\right\|\longrightarrow 0
  \qquad (h\downarrow 0).
\]
Here `F.product G` is pointwise multiplication. The proof uses the full family,
without choosing a limiting measure or a center.

* `hp.product_varying_left` allows the left test to vary with h under one eventual global bound.
* `hp.commutator hk F G` gives the same limit for the unscaled commutator.
* `hp.word hk W` compares `Test.wordOp W h` with `(Test.word W).op h` on the
  given states for any fixed finite list. The rightmost operator acts first.
  The empty list gives the identity. `hp.word_perm` allows any permutation.
* `exact_word_bound hk W hC` says that for \(C\geq0\), the absolute pointwise
  product is bounded by \(C\) on \(K\) exactly when every supported family has
  \(\limsup_{h\downarrow0}\|T_h(F_1)\cdots T_h(F_n)\psi_h\|\le C\).

These are limits on supported families. They give neither operator norm convergence
on the whole neutral space nor a limit after division of the commutator by h.

## Proof guide

1. Let \(A\) be the coherent isometry. The projection error
   \(R_h(G)x=G(\sqrt h\,\cdot)Ax-A T_h(G)x\) is orthogonal to the range of \(A\).
   The product defect paired with a vector \(y\) is, up to sign,
   \(\langle R_h(F)y,R_h(G)x\rangle\). Taking \(y\) equal to the defect gives
   the bound \(\|F\|_\infty\|R_h(G)x\|\) in `Test.product_error`.
2. Bounded continuous probes with \(\|R_h(G)x\|\le C_G\sqrt h\,\|x\|\)
   form a real algebra on all labels. `Leakage.cylinder` uses the Osgood ladder
   estimate to include smooth cylinders with bounded first and second derivatives.
   A smooth bump on one differing coordinate separates two labels.
3. Stone–Weierstrass gives approximation on the compact set of translates of \(K\).
   Averaging the squared difference with `husimi_orbit` makes it an invariant test,
   so support controls the actual Gaussian L² error. This proves `hp.residual`
   even for noninvariant probes. The approximating probe is fixed before taking
   the limit in h.
4. For a word, replace its tail by the pointwise product and bound the propagated
   error by the first operator norm. Apply the binary theorem to the original
   input. Intermediate vectors need no support assumption.
