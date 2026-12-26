import ClockFlow.Innovation
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! One-sided silence with a nonzero adjacent response forces a
bilateral orthonormal shift, anchored at both ports. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

def clock (U : E ≃ₗᵢ[ℝ] E) (x : E) := Orthonormal ℝ fun j : ℤ => tick U j x

theorem silent.bilateral (h : silent U x x) (p : ‖x‖ = 1) : clock U x := by
  apply orthonormal_iff_ite.mpr
  intro i j
  dsimp only
  split_ifs with e
  · rw [e,translate,real_inner_self_eq_norm_sq,p,one_pow]
  rcases lt_or_gt_of_ne e with t|t
  · rw [relative]
    exact h _ (sub_pos.mpr t)
  rw [real_inner_comm,relative]
  exact h _ (sub_pos.mpr t)

theorem clock.out (h : clock U x) (p : 0 < i) : inner ℝ x (tick U i x) = 0 := by
  have f := orthonormal_iff_ite.mp h 0 i
  simpa only [origin,if_neg (ne_of_lt p)] using f

theorem clock.infinite (h : clock U x) : ¬FiniteDimensional ℝ E := by
  intro e
  haveI : Finite ℤ := (Orthonormal.linearIndependent h).finite
  exact not_finite ℤ

variable [CompleteSpace E]

def hand (U : E ≃ₗᵢ[ℝ] E) (a : E) := ‖fresh U a‖⁻¹ • fresh U a

theorem exhibit (v : fresh U a ≠ 0) : clock U (hand U a) := by
  refine silent.bilateral ?_ ?_
  · intro i t
    rw [hand,tick,map_smul,real_inner_smul_right,real_inner_smul_left]
    have q := fresh_wanders (U := U) (a := a) i t
    rw [tick] at q
    rw [q,mul_zero,mul_zero]
  rw [hand,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr v)]

theorem hand_anchor (v : fresh U a ≠ 0) : inner ℝ (hand U a) a = ‖fresh U a‖ := by
  rw [hand,real_inner_smul_left,fresh_energy,pow_two,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr v)]

theorem hand_response (h : silent U a b) :
    inner ℝ b (hand U a) = ‖fresh U a‖⁻¹ * inner ℝ b a := by
  rw [hand,real_inner_smul_right,h.agree]

theorem clock.iff_signal :
    (∃ a b, silent U a b ∧ inner ℝ b a ≠ 0) ↔ ∃ x, clock U x := by
  constructor
  · intro e
    obtain ⟨a,b,h,p⟩ := e
    exact ⟨_,exhibit (h.nonzero p)⟩
  rintro ⟨x,h⟩
  refine ⟨x,x,fun _ p => h.out p,?_⟩
  have e : inner ℝ x x = 1 := by simpa only [origin,ite_true] using orthonormal_iff_ite.mp h 0 0
  rw [e]
  exact one_ne_zero

end ClockFlow.Arrow
