import GowdyVolumeUVSumBase
import GowdyUVBound

/-! # Summable complex phase errors on every bounded parameter set -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

theorem summable_sq : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h)

theorem phase_eq (t : ℝ) : phase (-t) = Complex.exp (-Complex.I * (t:ℂ)) := by
  rw [Weyl.phase,Complex.ofReal_neg,neg_mul,neg_mul,mul_comm]

theorem envelope (T : ℝ) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ {k a b : ℝ}, |k| ≤ T → |a| ≤ T → |b| ≤ T →
      ∀ n : ℕ, ‖⟪ground.val,dressed k a b n ground.val⟫_ℂ - 1‖ ≤ d n := by
  obtain ⟨C,hC,he⟩ := phase_bound_ne T
  refine ⟨_,summable_sq.mul_left (C*T^2 / (8*Real.pi)^2),?_⟩
  intro k a b hk ha hb n
  by_cases h : k = 0
  · rw [h,dressed_zero,Product.vacuum_inner,sub_self,norm_zero]
    positivity
  rw [dressed_vac h,phase_eq]
  refine (he (solve (omega k n) a) b (omega_ne h n) ha hb).2.trans ?_
  have ht : k^2 ≤ T^2 := sq_le_sq.mpr (hk.trans (le_abs_self _))
  calc
    _ = C*k^2 / (8*Real.pi)^2 * (1/((n:ℝ)+1)^2) := by
      rw [omega,div_pow,mul_pow,div_div_eq_mul_div,div_mul_eq_div_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC.le) (sq_nonneg _))
      (by positivity)

theorem admissible (k a b : ℝ) : Admissible ground (dressed k a b) := by
  obtain ⟨d,hd,he⟩ := envelope (max |k| (max |a| |b|))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (he (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))) hd

#print axioms summable_sq
#print axioms phase_eq
#print axioms envelope
#print axioms admissible

end ADM.Gowdy.VolumeUV
