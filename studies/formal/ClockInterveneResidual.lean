import Formal.ClockInterveneRow

/-! The departure from a fair parity is a linear functional of [H,ρ].
For a finite ensemble, Young's inequality and row sums control this
functional in terms of the vector residuals. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset Complex
open scoped ComplexConjugate

theorem paired_trace (ρ : Kernel) (d e : Bool) :
    28764 * sign (d && e) *
      conj (∑ x, if x D = d then ρ x (reflectBits e x) else 0) =
    inner (comm ρ) (transform (witness d e)) := by
  rw [← transfer]
  have h : conj (∑ x, if x D = d then ρ x (reflectBits e x) else 0) =
      inner ρ (observable d e) := by
    simp [map_sum,inner,observable,ite_and,apply_ite (⇑(conj : ℂ →+* ℂ))]
  rw [h]
  simp only [inner,mul_sum,identity]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sign_norm (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

theorem route_estimate (ρ : Kernel) (d e : Bool) :
    28764 * ‖∑ x, if x D = d then ρ x (reflectBits e x) else 0‖ ≤
      ∑ x, ∑ y, ‖comm ρ x y‖ * ↑|witness d e x y| := by
  have h := congrArg (fun c : ℂ => ‖c‖) (paired_trace ρ d e)
  dsimp at h
  rw [norm_mul,norm_mul,sign_norm,mul_one,norm_conj,norm_ofNat] at h
  rw [h,inner]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  simp [transform,sign_norm]

def defect (ρ : Kernel) (e : Bool) := ∑ x, ∑ y, ‖comm ρ x y‖ * cost e x y

theorem trace_estimate (ρ : Kernel) (e : Bool) :
    28764 * ‖∑ x, ρ x (reflectBits e x)‖ ≤ defect ρ e := by
  let p (d : Bool) := ∑ x, if x D = d then ρ x (reflectBits e x) else 0
  have h : ∑ x, ρ x (reflectBits e x) = p false + p true := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by cases x D <;> simp
  rw [h]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 28764)).trans ?_
  rw [mul_add]
  simpa only [defect,cost,Int.cast_add,mul_add,sum_add_distrib] using
    add_le_add (route_estimate ρ false e) (route_estimate ρ true e)

theorem weighted_cost (e : Bool) (f : Bits → ℝ) (h : ∀ x, 0 ≤ f x) :
    ∑ x, ∑ y, (f x + f y) * cost e x y ≤ 2 * 177870 * ∑ x, f x := by
  have a : (∑ x, ∑ y, f y * cost e x y) = ∑ x, ∑ y, f x * cost e x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [cost_symm]
  have b : ∑ x, ∑ y, f x * cost e x y ≤ 177870 * ∑ x, f x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum,mul_comm (f x)]
    exact mul_le_mul_of_nonneg_right (cost_bound e x) (h x)
  simp only [add_mul,sum_add_distrib,a]
  linarith

end ClockNetwork.Intervene.Relay
