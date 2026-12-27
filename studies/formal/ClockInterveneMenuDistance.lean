import Formal.ClockInterveneMenuMetric

/-! The weighted sum of squared differences between agreement rates is exactly one quarter the squared Hilbert-Schmidt distance between the visible parts. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] [Fintype B]
variable {H : A → ℝ} {K : B → ℝ} {R S : Table (A × B)}

def discrepancy (H : A → ℝ) (K : B → ℝ) (R S : Table (A × B)) : ℝ :=
  ∑ q : Button K, cellWeight q * ∑ p : Button H, cellWeight p * (rate R p q - rate S p q)^2

theorem buttons (H : A → ℝ) (f : A → A → ℝ) :
    ∑ p : Button H, f p.val.1 p.val.2 =
    ∑ i, ∑ j, if H i = H j then f i j else 0 := by
  have a := Fintype.sum_subtype_add_sum_subtype
      (fun p : A × A => H p.1 = H p.2) (fun p => if H p.1 = H p.2 then f p.1 p.2 else 0)
  simp only [Fintype.sum_prod_type] at a
  have e : (∑ p : {p : A × A // ¬H p.1 = H p.2},
      if H p.val.1 = H p.val.2 then f p.val.1 p.val.2 else 0) = 0 :=
    sum_eq_zero fun p _ => if_neg p.property
  rw [e,add_zero] at a
  exact Eq.trans (sum_congr rfl fun p _ => (if_pos p.property).symm) a

theorem double_square (H : A → ℝ) (K : B → ℝ) (T : Table (A × B)) :
    ∑ q : Button K, cellWeight q * ∑ p : Button H, cellWeight p * ‖weight T (tensor (ask p) (ask q))‖^2 =
    ∑ x, ∑ y, ‖view H K T x y‖^2 := by
  simp only [expand,single_square,mul_sum]
  rw [sum_comm]
  have inner (p : Button H) :
      ∑ q : Button K, cellWeight q * ‖weight
        (fun u v => T (p.val.1,u) (p.val.2,v)) (ask q)‖^2 =
      ∑ u, ∑ v, if K u = K v then ‖T (p.val.1,u) (p.val.2,v)‖^2 else 0 := by
    rw [single_square,buttons K (fun u v => ‖T (p.val.1,u) (p.val.2,v)‖^2)]
  simp only [inner]
  rw [buttons H (fun i j => ∑ u, ∑ v, if K u = K v then ‖T (i,u) (j,v)‖^2 else 0)]
  simp only [Fintype.sum_prod_type,shown,ite_and]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : H i = H j
  · simp only [h,if_true]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split <;> simp
  simp [h]

theorem difference_weight [Fintype X] (R S F : Table X) :
    weight (R-S) F = weight R F - weight S F := by
  simp only [weight,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem euclidean (H : A → ℝ) (K : B → ℝ) (r : State R) (s : State S) :
    ∑ x, ∑ y, ‖(view H K R - view H K S) x y‖^2 =
    4 * discrepancy H K R S := by
  have d : view H K R - view H K S = view H K (R-S) := by
    funext x y
    simp only [Pi.sub_apply,shown]
    split <;> simp
  rw [d,← double_square,discrepancy,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_left_comm (4:ℝ),mul_sum _ _ (4:ℝ)]
  refine congrArg (cellWeight q * ·) (sum_congr rfl fun p _ => ?_)
  rw [mul_left_comm (4:ℝ),difference_weight,← observable r,← observable s,
    ← ofReal_sub,sub_sub_sub_cancel_right,← mul_sub,norm_real,Real.norm_eq_abs,sq_abs]
  ring

end Menu

end ClockNetwork.Intervene.Visibility
