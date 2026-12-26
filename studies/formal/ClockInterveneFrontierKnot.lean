import Formal.ClockInterveneFrontierLines

/-! Exact detection at each bend of the curve. Holding the false-positive level below the first bend only scales all the scores together. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def inverse (n : ℕ) := ((n:ℝ)+1)⁻¹
def slope (n : ℕ) : ℝ := n*((n:ℝ)+1)*(2*(n:ℝ)+1)/3

theorem inv_pos (n : ℕ) : 0 < inverse n := by unfold inverse; positivity
theorem inv_le (n : ℕ) : inverse n ≤ 1 := by
  unfold inverse
  exact inv_le_one_of_one_le₀ (by simp)

theorem factor (n : ℕ) : ((n:ℝ)+1)*inverse n = 1 :=
  mul_inv_cancel₀ (by positivity)

theorem repeat_at (n : ℕ) : penalty (n+1) (inverse n) = penalty n (inverse n) := by
  rw [add_term,factor,sub_self,mul_zero,add_zero]

theorem height (n : ℕ) : penalty n (inverse n) = (((n:ℝ)+1)^2 - 1)/3 := by
  unfold penalty inverse
  field_simp
  ring

theorem difference (n : ℕ) (x y : ℝ) :
    penalty n x - penalty n y = (y-x)*slope n := by
  unfold penalty slope
  ring

variable {a b n : ℕ}

theorem at_knot (p : n < a) (q : n < b) :
    a*(b:ℝ)*(1 - curve (ladder a b) (inverse n)) = penalty n (inverse n) := by
  apply partial_ladder p q (inv_pos _).le _ (factor _).ge
  linarith [factor n,inv_pos n]

theorem exact_curve (p : n < a) (q : n < b) :
    curve (ladder a b) (inverse n) =
      1 - (((n:ℝ)+1)^2 - 1)/(3*a*b) := by
  have h := at_knot p q
  rw [height] at h
  have u : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
  have v : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  field_simp
  linarith

theorem linear_region [Fintype X] (G : X → ℝ)
    (l : ∀ x, count G (G x) ≤ (n:ℝ)+1) {α : ℝ} (t : α ≤ inverse n) :
    curve G α = (α*((n:ℝ)+1))*curve G (inverse n) := by
  rw [volume,volume,mul_left_comm (α*_ : ℝ),mul_sum _ _ (α*_ : ℝ)]
  refine congrArg ((Fintype.card X:ℝ)⁻¹ * ·) (sum_congr rfl fun x _ => ?_)
  have p := (mul_le_mul_of_nonneg_right (l x) (inv_pos n).le).trans_eq (factor n)
  have q := (mul_le_mul_of_nonneg_left t (count_pos G (member G x)).le).trans p
  rw [credit,credit,min_eq_right p,min_eq_right q]
  linear_combination (norm := ring) -(α*count G (G x)) * factor n
end Frontier

end ClockNetwork.Intervene.Visibility
