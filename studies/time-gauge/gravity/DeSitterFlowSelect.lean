import DeSitterFlowBound

/-! # Which multiple of the conformal momentum correction works?

For all fixed real d, use r_d = p/a + d H a y/2. At distinct
scale factors, every d ≠ 1 has nonsummable mixing. The lower estimate
is independent of the rapidly varying rotation angle. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

def mismatch (d c s t : ℝ) :=
  (scale c t - scale c s) * slope d 0 / (1+2*(scale c s * slope d (scale c s)))

variable {d c s t k : ℝ}

theorem mismatch_pos (hd : d ≠ 1) (hs : scale c s < scale c t) :
    0 < mismatch d c s t := by
  have h₁ := scale_nonneg c s
  have h₂ := slope_nonneg d (scale c s)
  have h₃ := abs_pos.mpr (sub_ne_zero.mpr hd.symm)
  rw [mismatch,slope_zero]
  exact div_pos (mul_pos (sub_pos.mpr hs) (by positivity)) (by positivity)

theorem transform_lower (d : ℝ) (hs : scale c s ≤ scale c t) (hk : 1 ≤ k) :
    mismatch d c s t / k ≤ ‖(transform d c k s t).beta‖ := by
  have hp := zero_lt_one.trans_le hk
  have h₀ := scale_nonneg c s
  have h₁ := div_nonneg h₀ hp.le
  have h₂ := div_le_div_of_nonneg_right hs hp.le
  have h₃ := div_le_self h₀ hk
  have h₄ : ‖(frame d c k s).beta‖ ≤ scale c s * slope d (scale c s) := by
    rw [frame_beta d c s hp]
    exact mul_le_mul h₃ (slope_mono d h₁ h₃) (slope_nonneg _ _) h₀
  have e : (scale c t - scale c s) * slope d 0 / k ≤
      ‖(frame d c k t).beta‖ - ‖(frame d c k s).beta‖ := by
    rw [frame_beta d c t hp,frame_beta d c s hp]
    calc
      _ = (scale c t/k - scale c s/k) * slope d 0 := by ring
      _ ≤ (scale c t/k - scale c s/k) * slope d (scale c t/k) :=
        mul_le_mul_of_nonneg_left (slope_mono d le_rfl (h₁.trans h₂)) (sub_nonneg.mpr h₂)
      _ ≤ _ := by
        rw [sub_mul]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (slope_mono d h₁ h₂) h₁) _
  have h₅ := slope_nonneg d (scale c s)
  rw [mismatch,div_right_comm,div_le_iff₀ (by positivity)]
  refine e.trans ((transfer_lower (frame_det d c k s) (frame_det d c k t)).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₄ (by norm_num))) (norm_nonneg _)

theorem transform_diverges (hd : d ≠ 1) (hs : scale c s < scale c t) :
    ¬Square (fun k => transform d c k s t) :=
  not_square_of_bound (mismatch_pos hd hs) (fun _ hk => transform_lower d hs.le hk)

theorem square_ident : Square (fun _ => ident) := by
  have e : ident.beta = 0 := by apply Complex.ext <;> simp [Step.beta,ident]
  simp [Square,e]
  exact summable_zero

theorem transform_square_iff (hc : c ≠ 0) (d s t : ℝ) :
    Square (fun k => transform d c k s t) ↔ d = 1 ∨ s = t := by
  constructor
  · intro h
    by_contra! hn
    rcases lt_or_gt_of_ne (scale_ne hc hn.2) with e | e
    · exact transform_diverges hn.1 e h
    apply transform_diverges hn.1 e
    unfold Square at h ⊢
    exact h.congr (fun m => by
      dsimp only
      rw [transform_reverse d c (freq m) s t,Step.adj_beta_sq])
  · rintro (rfl|rfl)
    · exact corrected_square c s t
    simp only [transform_self]
    exact square_ident

theorem plain_square_iff (hc : c ≠ 0) (s t : ℝ) :
    Square (fun k => plain c k s t) ↔ s = t := by
  simpa only [plain,zero_ne_one,false_or] using transform_square_iff hc 0 s t

#print axioms transform_lower
#print axioms transform_diverges
#print axioms transform_square_iff
#print axioms plain_square_iff

end ADM.Quantum.HJ.Flow.DeSitter
