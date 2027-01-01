import GowdyArealHardyLeak

/-! # Quantitative failure of sharpness on every positive unit vector

For a positive-energy input the difference of the first and second moments
of the compressed effect equals the squared negative-energy leakage. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {S : Set ℝ} {x : Kin E}

theorem compress_mean (hS : MeasurableSet S) (hx : Positive x) :
    (⟪x,compress hS x⟫_ℂ).re = ‖read hS x‖^2 := by
  rw [compress_apply hS hx,← pos_inner,pos_eq hx,← inner_self_eq_norm_sq (𝕜 := ℂ),
    read_inner,read_idem]
  rfl

theorem compress_probability (hS : MeasurableSet S) (hx : Positive x) :
    (⟪x,compress hS x⟫_ℂ).re = ‖event hS (fourier.symm x)‖^2 := by
  rw [compress_mean hS hx,read_apply,LinearIsometryEquiv.norm_map]

/-- The pointwise obstruction to idempotence. -/
theorem compress_defect (hS : MeasurableSet S) (hx : Positive x) :
    (⟪x,compress hS x - compress hS (compress hS x)⟫_ℂ).re =
      ‖neg (read hS x)‖^2 := by
  have he : (⟪x,compress hS (compress hS x)⟫_ℂ).re = ‖compress hS x‖^2 := by
    rw [← compress_inner]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [inner_sub_right,Complex.sub_re,compress_mean hS hx,he,compress_apply hS hx]
  linarith [pos_neg_sq (read hS x)]

theorem compress_idem_iff (hS : MeasurableSet S) (hx : Positive x) :
    compress hS (compress hS x) = compress hS x ↔ Positive (read hS x) := by
  constructor
  · intro he
    have h := compress_defect hS hx
    rw [he,sub_self,inner_zero_right,Complex.zero_re] at h
    exact (positive_iff_neg_eq_zero _).mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))
  · intro h
    have he : compress hS x = read hS x := (compress_apply hS hx).trans (pos_eq h)
    rw [he,compress_apply hS h,read_idem,pos_eq h]

/-- Every unit input of positive energy witnesses non-idempotence for some
bounded Borel event. The threshold can approach 1/16 from below. -/
theorem bounded_defect (hx : Positive x) (hn : ‖x‖ = 1) {c : ℝ} (hc : c < 1/16) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
      c < (⟪x,compress hS x - compress hS (compress hS x)⟫_ℂ).re := by
  have hs : Real.sqrt c < 1/4 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  obtain ⟨S,hS,hb,h⟩ := bounded_leakage hn hs
  refine ⟨S,hS,hb,?_⟩
  rw [compress_defect hS hx]
  exact (Real.sqrt_lt' ((Real.sqrt_nonneg c).trans_lt h)).mp h

theorem bounded_nonprojective (hx : Positive x) (hn : ‖x‖ = 1) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
      ¬Positive (read hS x) ∧ compress hS (compress hS x) ≠ compress hS x := by
  obtain ⟨S,hS,hb,h⟩ := bounded_leakage hn (c := 0) (by norm_num)
  have hn' : ¬Positive (read hS x) := fun hp =>
    h.ne' (norm_eq_zero.mpr ((positive_iff_neg_eq_zero _).mp hp))
  exact ⟨S,hS,hb,hn',mt (compress_idem_iff hS hx).mp hn'⟩

#print axioms compress_mean
#print axioms compress_probability
#print axioms compress_defect
#print axioms compress_idem_iff
#print axioms bounded_defect
#print axioms bounded_nonprojective

end ADM.Gowdy.ArealHardy
