import ClockFlow.Forward

/-! A commuting unitary whose inverse calibration is recoverable
has a two-coefficient linear-fractional relation on the original source. -/
noncomputable section
namespace ClockFlow.Calibration
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e x y : E}


def rest (X : E ≃ₗᵢ[ℂ] E) (e x : E) := x-inner ℂ (X e) x • X e

namespace Test
variable (h : Test U X e)
include h

theorem remove (x : E) : inner ℂ (X e) (rest X e x) = 0 := by
  rw [rest,inner_sub_right,inner_smul_right,X.inner_map_map,inner_self_eq_norm_sq_to_K,
    h.one]
  simp

theorem first : Defect U X e (rest X e e) := by
  intro n
  cases n with
  | zero => rw [pow_zero]; exact h.remove _
  | succ n =>
    rw [succ_op,rest,inner_sub_right,inner_smul_right,X.inner_map_map,h.quiet,
      mul_zero,sub_zero,h.commute,U.inner_map_eq_flip]
    apply h.transformed
    intro j
    rw [← U.inner_map_eq_flip]
    exact h.quiet _

theorem next (d : Defect U X e x) : Defect U X e (rest X e (U x)) := by
  intro n
  cases n with
  | zero => rw [pow_zero]; exact h.remove _
  | succ n =>
    rw [succ_op,rest,inner_sub_right,inner_smul_right,X.inner_map_map,h.quiet,
      mul_zero,sub_zero,h.commute,U.inner_map_map,d]

theorem constrain (f : Ahead U e x) (g : Defect U X e x)
    (d : Ahead U e y) (k : Defect U X e y) (p : inner ℂ x y = 0) :
    inner ℂ (rest X e (U x)) y = 0 := by
  have b := k 0
  rw [pow_zero] at b
  change inner ℂ (X e) y = 0 at b
  rw [rest,inner_sub_left,inner_smul_left,b,mul_zero,sub_zero]
  apply h.recover
  · intro n
    cases n with
    | zero => rw [pow_zero]; exact p
    | succ n => exact h.probe k f n
  · intro n
    cases n with
    | zero => rw [pow_zero]; exact inner_eq_zero_symm.mp p
    | succ n => exact h.probe g d n

theorem proportional (f : Ahead U e x) (g : Defect U X e x) :
    ∃ r : ℂ, rest X e (U x) = r • x := by
  by_cases p : x = 0
  · subst x
    exact ⟨0,by simp [rest]⟩
  let z := rest X e (U x)
  let r := inner ℂ x z / inner ℂ x x
  have q : inner ℂ x (z-r • x) = 0 := by
    unfold r
    rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ (inner_self_ne_zero.mpr p),sub_self]
  have d : Ahead U e z := f.shift.sub h.forward _
  have t := h.constrain f g (d.sub f r) ((h.next g).sub g r) q
  refine ⟨r,sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_)⟩
  change inner ℂ (z-r • x) (z-r • x) = 0
  rw [inner_sub_left,inner_smul_left,q,mul_zero,sub_zero]
  exact t

theorem identity :
    ∃ c r d : ℂ, U (e-c • X e) = r • (e-c • X e) + d • X e := by
  obtain ⟨r,f⟩ := h.proportional (begin_here.sub h.forward _) h.first
  exact ⟨inner ℂ (X e) e,r,inner ℂ (X e) (U (rest X e e)),sub_eq_iff_eq_add.mp f⟩

end Test
end ClockFlow.Calibration
