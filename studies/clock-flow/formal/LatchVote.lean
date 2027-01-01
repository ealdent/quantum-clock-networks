import ClockFlow.Latch
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent clock coordinates. Weight each mistaken vote by 2,
each correct one by 1/2. This certifies either majority, including ties. -/
noncomputable section
namespace ClockFlow.Latch
open Finset

def tilt (b : Bool) : ℝ := if b then 2 else 1/2
def law (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

variable {ι : Type*} [Fintype ι]

def many (b : ι → Bool) : Prop :=
  #{i | b i = false} ≤ #{i | b i = true}

instance (b : ι → Bool) : Decidable (many b) := by unfold many; infer_instance

theorem tilt_prod (b : ι → Bool) :
    (∏ i, tilt (b i)) = 2^#{i | b i = true} / 2^#{i | b i = false} := by
  have a : ∀ i, tilt (b i) = (if b i = true then 2 else 1) /
      (if b i = false then 2 else 1) := by
    intro i
    cases b i <;> norm_num [tilt]
  simp only [a,prod_div_distrib,← prod_filter,prod_const]

theorem majority [DecidableEq ι] (p : ι → ℝ) (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1/6) :
    (∑ b : ι → Bool, if many b then ∏ i, law (p i) (b i) else 0)
      ≤ (3/4:ℝ)^Fintype.card ι := by
  have l (i) (x) : 0 ≤ law (p i) x := by
    cases x <;> simp [law] <;> linarith [lo i,hi i]
  have t (x) : 0 ≤ tilt x := by cases x <;> norm_num [tilt]
  trans ∑ b : ι → Bool, ∏ i, law (p i) (b i)*tilt (b i)
  · apply sum_le_sum
    intro b _
    split_ifs with q
    · rw [prod_mul_distrib]
      apply le_mul_of_one_le_right (prod_nonneg (fun i _ => l i _))
      rw [tilt_prod,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by norm_num) q
    · exact prod_nonneg fun i _ => mul_nonneg (l i _) (t _)
  rw [← Fintype.prod_sum (fun i x => law (p i) x * tilt x)]
  change _ ≤ (3/4:ℝ)^#(univ : Finset ι)
  rw [← prod_const]
  refine prod_le_prod (fun i _ => sum_nonneg (fun x _ => mul_nonneg (l i x) (t x))) ?_
  intro i _
  simp [law,tilt]
  linarith [hi i]

end ClockFlow.Latch
