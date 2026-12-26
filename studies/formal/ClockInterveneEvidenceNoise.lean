import Formal.ClockInterveneEvidenceSample

/-! The second moment of the complex error over n independent rounds. The stationary alternative need not use independent rounds. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
variable {p : Sheet → ℝ} {z : ℂ}
def deviation (v : Fin n → Sheet) (z : ℂ) := ∑ i, (statistic (v i)-z)

theorem shift_zero {g : Sheet → ℝ} (s : Prob p) {x : ℝ}
    (u : ∑ v, g v * p v = x) :
    ∑ v, (g v-x) * p v = 0 := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,s.total,u,mul_one,sub_self]

theorem cost_axis (s : Prob p) {x : ℝ} (b : Bool)
    (u : ∑ v, axis b v * p v = x) : ∑ v, (axis b v-x)^2 * p v ≤ 1/4 := by
  have e : ∑ v, (axis b v-x)^2 * p v =
      ∑ v, ((axis b v)^2 * p v - 2*x*(axis b v*p v) + x^2*p v) :=
    sum_congr rfl fun v _ => by ring
  have t : ∑ v, (axis b v)^2 * p v ≤ 1/4 := by
    calc
      _ ≤ ∑ v, 1/4*p v :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (bounded _ _) (s.pos v)
      _ = _ := by rw [← mul_sum,s.total,mul_one]
  rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,s.total,u]
  nlinarith

theorem axis_variance (s : Prob p) {x : ℝ} (b : Bool)
    (u : ∑ v, axis b v * p v = x) (n : ℕ) :
    ∑ v : Fin n → Sheet, (∑ i, (axis b (v i) - x))^2 * copies n p v ≤ (n:ℝ)/4 := by
  rw [copies,add_variance _ s (fun v => axis b v - x) (shift_zero s u),Fintype.card_fin]
  linarith [mul_le_mul_of_nonneg_left (cost_axis s b u) (Nat.cast_nonneg (α := ℝ) n)]

theorem second (s : Prob p) (u : estimates p z) (n : ℕ) :
    ∑ v : Fin n → Sheet, ‖deviation v z‖^2 * copies n p v ≤ (n:ℝ)/2 := by
  simp only [Complex.sq_norm,normSq_apply,deviation,re_sum,im_sum,statistic,sub_re,sub_im,
    add_mul,sum_add_distrib,← sq]
  linarith [axis_variance s false u.1 n,axis_variance s true u.2 n]

theorem two_deviations (v : Fin n → Sheet) (z w : ℂ) :
    (n:ℝ) * ‖z-w‖ ≤ ‖deviation v z‖ + ‖deviation v w‖ := by
  have h := norm_sub_le (deviation v w) (deviation v z)
  have e : deviation v w - deviation v z = (n:ℂ)*(z-w) := by
    simp [deviation,← sum_sub_distrib,nsmul_eq_mul]
  rw [e,norm_mul,norm_natCast,add_comm] at h
  exact h
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
