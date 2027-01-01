import SignalInfo.Sharp.Moment

/-! Measure the signal and the normalized reference in an eigenbasis
of the observable. This preserves both moments for each distribution. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The classical entropy comparison and its support condition allow a
singular reference. Its total mass contributes the additive log term. -/
theorem varianceMeasure {E : Type} [Fintype E] [DecidableEq E] {X T : CMat E}
    (ps : X.PosSemidef) (tr : X.trace = 1) (k : T.IsHermitian)
    (V : Frame E) (q : E → ℝ) (hq : ∀ i, 0 ≤ q i)
    (supp : ∀ i, q i = 0 → (V.valᴴ * X * V.val) i i = 0)
    {L : ℝ} (pos : 0 < L) (sq : ∑ i, q i = L) :
    ∃ P Q : E → ℝ, (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧
      (∀ i, Q i = 0 → P i = 0) ∧ (∑ i, P i = 1) ∧ (∑ i, Q i = 1) ∧
      (∑ i, P i * k.eigenvalues i) = (X*T).trace.re ∧
      (∑ i, Q i * k.eigenvalues i) = (inBasis V q * T).trace.re / L ∧
      (∑ i, P i * (k.eigenvalues i)^2) = (X*(T*T)).trace.re ∧
      (∑ i, Q i * (k.eigenvalues i)^2) = (inBasis V q * (T*T)).trace.re / L ∧
      (∑ i, rel (P i) (Q i)) ≤ Real.log L -
        (vNEntropy ps.isHermitian + (∑ i, ((V.valᴴ * X * V.val) i i).re * Real.log (q i))) := by
  let W := k.eigenvectorUnitary
  let S := ps.isHermitian.eigenvectorUnitary
  let x := ps.isHermitian.eigenvalues
  let U : Frame E := star V * S
  let B : Frame E := star V * W
  let P := row (B.valᴴ * U.val) x
  let R := row B.valᴴ q
  have hx : ∀ i, 0 ≤ x i := ps.eigenvalues_nonneg
  have diag (A C : Frame E) (z : E → ℝ) (i : E) :
      ((C.valᴴ * inBasis A z * C.val) i i).re = row (C.valᴴ * A.val) z i := by
    rw [← Complex.ofReal_re (row _ _ _),← row_at,conjTranspose_mul,
      conjTranspose_conjTranspose,inBasis]
    simp only [Matrix.mul_assoc]
  have dx (C : Frame E) (i : E) :
      ((C.valᴴ * X * C.val) i i).re = row (C.valᴴ * S.val) x i := by
    conv_lhs => rw [show X = inBasis S x from spec ps.isHermitian]
    exact diag S C x i
  have sx (j : E) (z : q j = 0) : row U.val x j = 0 := by
    change row (V.valᴴ * S.val) x j = _
    rw [← dx,supp j z,Complex.zero_re]
  have sr : ∀ i, R i = 0 → P i = 0 := support U B hx hq sx
  have sp : ∑ i, P i = 1 := (row_total (star B * U) x).trans (spectrum_sum _ tr)
  have mass : ∑ i, R i = L := (row_total (star B) q).trans sq
  have changeBasis : B.valᴴ = W.valᴴ * V.val := by
    change (V.valᴴ * W.val)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have dp (i : E) : ((W.valᴴ * X * W.val) i i).re = P i := by
    unfold P
    rw [dx,changeBasis]
    change _ = row (W.valᴴ * V.val * (V.valᴴ * S.val)) x i
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ V.val V.valᴴ,right,Matrix.mul_one]
  have dr (i : E) : ((W.valᴴ * inBasis V q * W.val) i i).re = R i := by
    unfold R
    rw [diag,changeBasis]
  have op : T = inBasis W k.eigenvalues := spec k
  have op2 : T * T = inBasis W (fun i => (k.eigenvalues i)^2) := by
    conv_lhs => rw [op,inBasis_mul]
    simp only [pow_two]
  have test (M : CMat E) (r : E → ℝ) : (M * inBasis W r).trace.re =
      ∑ i, ((W.valᴴ * M * W.val) i i).re * r i := pin M W r
  refine ⟨P,fun i => R i / L,row_ge _ hx,fun i => div_nonneg (row_ge _ hq i) pos.le,
    fun i h => sr i ((div_eq_zero_iff.mp h).resolve_right pos.ne'),sp,?_,?_,?_,?_,?_,?_⟩
  · rw [← Finset.sum_div,mass,div_self pos.ne']
  · conv_rhs => rw [op,test]
    simp only [dp]
  · conv_rhs => rw [op,test]
    simp only [dr,div_mul_eq_mul_div,Finset.sum_div]
  · conv_rhs => rw [op2,test]
    simp only [dp]
  · conv_rhs => rw [op2,test]
    simp only [dr,div_mul_eq_mul_div,Finset.sum_div]
  · have scaleLog (i : E) : rel (P i) (R i / L) =
        rel (P i) (R i) + P i * Real.log L := by
      by_cases z : R i = 0
      · simp [rel,sr i z]
      rw [rel,rel,Real.log_div z pos.ne']
      ring
    have cmp := measured U B hx hq sx
    change (∑ i, rel (P i) (R i)) ≤
      (∑ i, x i * Real.log (x i)) - ∑ i, row U.val x i * Real.log (q i) at cmp
    simp only [scaleLog,sum_add_distrib,← Finset.sum_mul,sp,one_mul,dx]
    change _ ≤ Real.log L - (-(∑ i, x i * Real.log (x i)) +
      ∑ i, row U.val x i * Real.log (q i))
    linarith only [cmp]

end SignalRead.Sharp
