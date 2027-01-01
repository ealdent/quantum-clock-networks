import SliceTimeTileRows

/-! # Uniform square-root scaling of both maps -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

omit [CompleteSpace E] in
theorem left_rep (G V : ℝ → Op E) (a R t : ℝ) :
    Represents (leftField G V a R t) (left G V a R t) ∧
      ‖left G V a R t‖ ≤ 2 * Real.sqrt R := by
  apply represents_realize _ (Real.sqrt_nonneg R)
  · refine Eventually.of_forall fun z => ?_
    unfold leftField
    split
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg R) ContinuousLinearMap.norm_id_le
    · rw [norm_zero]; exact Real.sqrt_nonneg R
  · exact StronglyMeasurable.ite (measurableSet_le measurable_fst measurable_const)
      stronglyMeasurable_const stronglyMeasurable_const

theorem right_rep_bound (g : Regular G V) {M : ℝ} (h : Bounds G V a R M)
    (hR : 0 < R) (t : ℝ) :
    Represents (rightField G V a R t) (right G V a R t) ∧
      ‖right G V a R t‖ ≤ 2 * (4 * M^2 * Real.sqrt R) := by
  apply represents_realize _ (by positivity)
  · refine (h.kernel_bound hR).mono fun z hz => ?_
    unfold rightField
    split
    · have hp : 0 < 2 * Real.sqrt R := by positivity
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
      refine hz.trans_eq ?_
      calc
        _ = 8 * (Real.sqrt R)^2 * M^2 := by rw [Real.sq_sqrt hR.le]
        _ = _ := by ring
    · rw [norm_zero]; positivity
  · exact StronglyMeasurable.ite (measurableSet_le measurable_snd measurable_const)
      (stronglyMeasurable_const.smul (kernel_meas g a R)) stronglyMeasurable_const

theorem right_rep (g : Regular G V) (hR : 0 < R) (a t : ℝ) :
    Represents (rightField G V a R t) (right G V a R t) := by
  obtain ⟨_,h⟩ := bounds_at g a hR
  exact (right_rep_bound g h hR t).1

/-- The bound only uses the values and derivatives over the specified compact interval. -/
theorem budget_over (g : Regular G V) (l b : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ a R t : ℝ, l ≤ a → 0 < R → a+4*R ≤ b →
      ‖left G V a R t‖^2 ≤ D*R ∧ ‖right G V a R t‖^2 ≤ D*R := by
  obtain ⟨M,_,hM⟩ := bounds_over g l b
  refine ⟨4 + 64*M^4, by positivity, ?_⟩
  intro a R t hl hR hb
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg (left G V a R t)) (left_rep G V a R t).2 2).trans ?_
    rw [mul_pow,Real.sq_sqrt hR.le]
    nlinarith [mul_nonneg (pow_nonneg (sq_nonneg M) 2) hR.le]
  · have hb' := (right_rep_bound g (hM a R hl hR hb) hR t).2
    refine (pow_le_pow_left₀ (norm_nonneg (right G V a R t)) hb' 2).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt hR.le]
    nlinarith

theorem budget (g : Regular G V) :
    ∃ D : ℝ, 0 < D ∧ ∀ a R t : ℝ, |a| ≤ 5 → 0 < R → R ≤ 1 → t ∈ Icc a (a+4*R) →
      ‖left G V a R t‖^2 ≤ D*R ∧ ‖right G V a R t‖^2 ≤ D*R := by
  obtain ⟨D,hD,h⟩ := budget_over g (-10) 10
  refine ⟨D,hD,?_⟩
  intro a R t ha hR hu _
  obtain ⟨hl,hb⟩ := abs_le.mp ha
  exact h a R t (by linarith) hR (by linarith)

#print axioms right_rep
#print axioms budget_over
#print axioms budget
end ADM.Slice.TimeTile
