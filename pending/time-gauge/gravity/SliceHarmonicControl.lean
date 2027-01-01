import SliceHarmonicBarrier

/-! # Harmonic measure bound with four regularized boundary points -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Complex
variable {a b L E C τ : ℝ} {z : ℂ} {F : ℂ → ℂ}
  (hW : ∀ ⦃w : ℂ⦄, 0 ≤ w.re → Regular a b w → (W a b w).re ≤ 1)
  (h0 : ∀ ⦃t : ℝ⦄, |t| < a ∨ b < |t| → (W a b (t*I)).re = 0)

theorem pole_of_end {t : ℝ} (h : |t| = a ∨ |t| = b) : ¬ Regular a b (t*I) := by
  intro hr
  rcases hr with ⟨h₁,h₂,h₃,h₄⟩
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at h
    rcases h with rfl|rfl
    · exact h₂ (sub_self _)
    · exact h₄ (sub_self _)
  · rw [abs_of_nonpos ht] at h
    rcases h with rfl|rfl
    · exact h₁ (by simp)
    · exact h₃ (by simp)

include hW h0

theorem controlled (hτ : 0 < τ) (hL : 0 ≤ L)
    (hd : DiffContOnCl ℂ F {w | 0 < w.re})
    (hb : ∀ ⦃w : ℂ⦄, 0 ≤ w.re → ‖F w‖ ≤ 1)
    (ht : ∀ t : ℝ, a < |t| → |t| < b → ‖F (t*I)‖ ≤ Real.exp (-L))
    (hz : 0 ≤ z.re) :
    ‖cut τ a b z‖ * Real.exp (L*((W a b z).re-1)) * ‖F z‖ ≤ Real.exp (-L) := by
  rw [← barrier_norm,← norm_mul]
  refine half (F := fun w => barrier τ a b L w * F w)
    ((barrier_regular hW hτ hL).smul hd) ?_ ?_ hz
  · intro w hw
    rw [norm_mul]
    exact mul_le_one₀ ((barrier_le_cut hW τ hL hw).trans (cut_norm a b hτ hw))
      (norm_nonneg _) (hb hw)
  intro t
  have hw : 0 ≤ ((t:ℂ)*I).re := by simp
  rw [norm_mul]
  by_cases he : |t| = a ∨ |t| = b
  · rw [barrier_norm,cut_zero τ (pole_of_end he),norm_zero,zero_mul,zero_mul]
    exact (Real.exp_pos _).le
  by_cases ho : |t| < a ∨ b < |t|
  · refine (mul_le_of_le_one_right (norm_nonneg _) (hb hw)).trans ?_
    rw [barrier_norm,h0 ho,zero_sub,mul_neg,mul_one]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (cut_norm _ _ hτ hw)
  push Not at he ho
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((barrier_le_cut hW τ hL hw).trans (cut_norm a b hτ hw))).trans
    (ht t (lt_of_le_of_ne ho.1 (Ne.symm he.1)) (lt_of_le_of_ne ho.2 he.2))

#print axioms pole_of_end
#print axioms controlled

end Confidence.Harmonic

end ADM.Slice
