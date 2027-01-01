import ModularTime.AreaDateSobolev

/-! A mean square constraint on the speed forces a lower bound on the
mean modulus of the overlap. Each segment may use its own real Hilbert path. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] {B : ℝ}

theorem segment_average (u v : I → ℝ → E) (c : I → ℝ)
    (hpath : ∀ i, Segment (u i) (v i))
    (hc : ∀ i, ⟪u i 0,u i 1⟫_ℝ ≤ c i)
    (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (hB : 0 ≤ B)
    (he : (∑ i, action (v i)) ≤ (Fintype.card I:ℝ)*B^2) :
    (Fintype.card I:ℝ)*cos (min B (π/2)) ≤ ∑ i, c i := by
  rcases le_total B (π/2) with h|h
  · rw [min_eq_left h]
    have ha : B ∈ Set.Icc 0 π := ⟨hB,h.trans (by linarith [pi_pos])⟩
    have hl (i : I) : cos B + sinSlope B * (B^2-action (v i))/2 ≤ c i := by
      have ht := cosine_support ha (arccos (c i))
      rw [cos_arccos (by linarith [h0 i]) (h1 i)] at ht
      have ha' := (hpath i).angle (hc i)
      linarith only [ht,mul_le_mul_of_nonneg_left ha' (slope_nonneg ha)]
    have hh := sum_le_sum (s:=univ) fun i _ => hl i
    rw [sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib] at hh
    simp only [sum_const,card_univ,nsmul_eq_mul] at hh
    exact (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (slope_nonneg ha) (sub_nonneg.mpr he)) (by norm_num))).trans hh
  · rw [min_eq_right h,cos_pi_div_two,mul_zero]
    exact sum_nonneg fun i _ => h0 i

end ModularTime.Gowdy.HistoryReader.Date
