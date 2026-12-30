# Vanishing inverse volume kills the negative-weight ideal

Let \(G\) be any family of labels containing every `Half.Low` label. Let \(\ell\) be complex linear on the corresponding test space, positive on every test pointwise nonnegative at every smooth configuration. Write \(v=\sqrt{\det q}\), \(w=v^{-1}\), and \(I\) for the normalized torus average. Then

\[
 \ell(I[w])=0 \quad\Longleftrightarrow\quad
 \ell\bigl(\operatorname{span}\{I[a]p\mid a \text{ has negative weight},\ p\text{ a test}\}\bigr)=0 .
\]

Every test in this ideal also has zero square norm. The proof assumes neither normalization nor any constraint, continuity or covariance. The family need only contain all negative labels. In particular membership of the positive-weight volume is unnecessary.

## Proof

1. For any real density \(b\) and real \(t\), actual positive metrics give
   \[
    I[b^2 v]+t I[b]+\tfrac{t^2}{4}I[w]
      = I[(vb+t/2)^2/v]\ge0.
   \]
   If \(b,b^2v\) are admitted, applying \(\ell\) leaves an affine function of every real \(t\) that is always a nonnegative real number. Its slope \(\ell(I[b])\) vanishes.
2. A label with negative integrated dilation weight has a representative \(b\) with the same integral and a definite local weight \(d<0\), by `Half.Low.pure`. Repeatedly square \(b\) until the local weight \(2^n d\) is less than \(-3/2\). At that stage both the density and its square times \(v\) have negative weight. Step 1 applies.
3. Descend through the powers of two. At every step \(I[b]^2\le I[b^2]\) by Cauchy–Schwarz on the normalized torus. A vanishing expectation of the right side therefore gives zero norm for \(I[b]\). Positivity on squares makes it orthogonal to every test, including the unit. This proves vanishing on all the original low insertions.
4. Their algebraic span is closed under multiplication by any test. A test \(p\) in this span thus has \(\ell(\bar p p)=0\), and maps to zero in any linear realization of those squared norms. The converse in the displayed equivalence uses \(w\) itself, which has weight \(-3/2\).

The geometric order enters through both the weighted square and the inequality between a square of an integral and an integral of a square. The argument gives no implication from positivity on algebraic squares alone.

## Lean API

Import `InverseNull`, namespace `ADM.Quantum.InverseNull`. With `ho : Weight.OrderPositive ℓ`, `hG : ∀ {b}, Half.Low b → G b` and `hw : ℓ (Weight.OrderTest.label (hG inverse_low)) = 0`, the following are direct applications.

- `insert_zero ho hG hw ha p` and `insert_null ho hG hw ha p` give expectation and squared-norm zero on `Weight.insert (hG ha) p`.
- `times_zero` and `times_null` use `Weight.OrderTest.times`.
- `ideal_iff ho hG` gives the equivalence. `ideal_null ho hG hw` covers all finite sums.
- `realized_zero ho hG hw hj ha p` applies to any `Weight.Realizes ℓ j`.

The three source modules are `InverseNullGeometry`, `InverseNullOrder` and `InverseNull`. External dependencies are `HalfPure`, `KernelTraceMean`, `WeightOrderGeometry` and `WeightOrderQuotient`.

All three modules passed incremental Lean 4.24 checks with `-j2 --trust=0 -DwarningAsError=true`. A combined import and `#print axioms` audit of all 24 public declarations, including 23 theorems, reported only `propext`, `Classical.choice` and `Quot.sound`.
