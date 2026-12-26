import Formal.ClockCloningContract

/-!
An unnormalized support line for any threshold, including both endpoints. At zero slope the local-score assumption disappears.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

namespace Ensemble

variable (A : J → Piece d)

theorem tangent {b : ℝ} (h : 0 ≤ a) (t : 0 < amount A) (s : a*b ≤ a*localScore A) :
    (∑ j, (A j).adjusted a * totalPrice d a) ≤
      (d:ℝ)^2 * amount A * (factor d a * (1+a*(1-b))) := by
  have p := dp d
  rw [localScore,← mul_div_assoc,le_div_iff₀ (by positivity)] at s
  have w : totalPrice d a = d * factor d a :=
    (mul_div_cancel₀ _ p.ne').symm
  simp only [Piece.adjusted,← sum_mul,sum_sub_distrib,← mul_sum,w]
  have v := mul_le_mul_of_nonneg_left s (mul_pos p (factor_pos (d:=d) h)).le
  unfold amount single at *
  linear_combination v

theorem line_bound {b : ℝ} (h : 0 ≤ a) (t : 0 < amount A) (s : a*b ≤ a*localScore A) :
    jointScore A ≤ factor d a * (1+a*(1-b)) := by
  have p := dp d
  rw [jointScore,div_le_iff₀ (by positivity),mul_comm]
  exact (sum_le_sum fun j _ => (A j).support h).trans (tangent A h t s)

theorem level_cost (g : fits A) (t : 0 < amount A) (f : Witness.factor d 0 ≤ jointScore A) :
    probability A ≤ Cloning.success d 0 := by
  have p := dp d
  have h := le_refl (0:ℝ)
  have u := tangent A (b:=0) h t (by simp)
  simp only [zero_mul,add_zero,mul_one] at u
  rw [jointScore,le_div_iff₀ (by positivity),mul_comm] at f
  have w : both A = ∑ j, (A j).adjusted 0 * totalPrice d 0 :=
    le_antisymm (sum_le_sum fun _ _ => Piece.support _ h) (u.trans f)
  have y (j : J) : (A j).Equality 0 :=
    (sum_eq_sum_iff_of_le (fun i _ => (A i).support h)).mp w j (mem_univ _)
  unfold probability Cloning.success
  apply div_le_div_of_nonneg_right _ p.le
  rw [le_div_iff₀ (peak_pos h),amount,sum_mul]
  simp_rw [fun j => (A j).ratio h (y j)]
  rw [← sum_mul,sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith [g (center d),g (upper d)]) (volume_pos h).le

theorem identity_bound (t : 0 < amount A) (s : 1 ≤ localScore A) :
    jointScore A ≤ 1/d := by
  open Filter in
    apply ge_of_tendsto (factor_limit (d:=d))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    simpa only [sub_self,mul_zero,add_zero,mul_one] using
      line_bound A ha t (mul_le_mul_of_nonneg_left s ha)

end Ensemble

end ClockNetwork.Cloning
