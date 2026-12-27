import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! An elementary finite Gibbs inequality with its equality condition. -/
namespace ClockStationary
open Real Finset
noncomputable section

theorem tangent {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    negMulLog p ≤ p * (-log q) + q - p ∧
    (negMulLog p = p * (-log q) + q - p → p = q) := by
  rw [negMulLog_def]
  have eq : p * (q/p) = q := mul_div_cancel₀ _ hp.ne'
  constructor
  · have m := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne'] at m
    linarith only [mul_le_mul_of_nonneg_left m hp.le,eq]
  intro h
  by_contra ne
  have m := log_lt_sub_one_of_pos (div_pos hq hp) (mt (div_eq_one_iff_eq hp.ne').mp (Ne.symm ne))
  rw [log_div hq.ne' hp.ne'] at m
  linarith only [mul_lt_mul_of_pos_left m hp,eq,h]

/-- A reference measure of total mass at most one suffices. -/
theorem gibbs {I : Type} [Fintype I] {p q : I → ℝ} (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (sq : ∑ i, q i ≤ 1) :
    (∑ i, negMulLog (p i)) ≤ (∑ i, p i * (-log (q i))) ∧
    ((∑ i, negMulLog (p i)) = (∑ i, p i * (-log (q i))) →
      (∑ i, q i) = 1 ∧ p = q) := by
  have k (i) (_ : i ∈ univ) := (tangent (hp i) (hq i)).1
  have m := sum_le_sum k
  rw [sum_sub_distrib,sum_add_distrib,sp] at m
  refine ⟨by linarith,fun h => ⟨by linarith,?_⟩⟩
  funext i
  refine (tangent (hp i) (hq i)).2 ((sum_eq_sum_iff_of_le k).mp ?_ i (mem_univ _))
  rw [sum_sub_distrib,sum_add_distrib,sp]
  linarith

theorem binary {I : Type} [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (size : Fintype.card I = 2) (full : log 2 ≤ ∑ i, negMulLog (p i)) : ∀ i, p i = 1/2 := by
  have w : (∑ _ : I, (1:ℝ)/2) = 1 := by simp [size]
  have v := gibbs hp sp (fun _ => by norm_num : ∀ _ : I, (0:ℝ) < 1/2) w.le
  have e : (∑ i, p i * (-log (1/2))) = log 2 := by
    rw [← Finset.sum_mul,sp,one_mul,one_div,log_inv,neg_neg]
  have h := (v.2 (v.1.antisymm (e.le.trans full))).2
  exact congrFun h

end
end ClockStationary
