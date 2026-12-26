import Formal.ClockInterveneRepeat

/-! The probability of assigning at least as much likelihood to a wrong setting as to the true one decays exponentially for independent repeats. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable [Fintype A]
def affinity (p q : A → ℝ) := ∑ y, Real.sqrt (p y * q y)
def copies (n : ℕ) (p : A → ℝ) := joint (fun _ : Fin n => p)

theorem affinity_nonneg (p q : A → ℝ) : 0 ≤ affinity p q :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem affinity_strict {p q : A → ℝ} (h : Prob p) (k : Prob q) (d : p ≠ q) :
    affinity p q < 1 := by
  obtain ⟨a,ne⟩ := Function.ne_iff.mp d
  have t (x : A) : 0 ≤ p x + q x := add_nonneg (h.pos _) (k.pos _)
  have z (x : A) := Real.sq_sqrt (mul_nonneg (h.pos x) (k.pos x))
  calc
    _ < ∑ x, ((p x + q x)/2) := by
      apply sum_lt_sum
      · intro i _
        nlinarith [t i,z i,sq_nonneg (p i - q i)]
      refine ⟨a,mem_univ _,?_⟩
      nlinarith [t a,z a,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    _ = 1 := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,h.total,k.total]
      norm_num

theorem valid_copies {p : A → ℝ} (h : Prob p) (n : ℕ) : Prob (copies n p) :=
  joint_valid (A := Fin n) fun _ => h

theorem powered {p q : A → ℝ} (h : Prob p) (k : Prob q) (n : ℕ) :
    affinity (copies n p) (copies n q) = (affinity p q)^n := by
  calc
    _ = ∑ x : Fin n → A, ∏ i, Real.sqrt (p (x i) * q (x i)) := by
      refine sum_congr rfl fun x _ => ?_
      have m := (valid_copies h n).pos x
      have w := (valid_copies k n).pos x
      have b : 0 ≤ ∏ i, Real.sqrt (p (x i) * q (x i)) :=
        prod_nonneg fun i _ => Real.sqrt_nonneg _
      have f := Real.sq_sqrt (mul_nonneg m w)
      have g : (∏ i, Real.sqrt (p (x i) * q (x i)))^2 = copies n p x * copies n q x := by
        rw [← prod_pow,copies,copies,joint,joint,← prod_mul_distrib]
        exact prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (h.pos _) (k.pos _))
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _) b).mp (f.trans g.symm)
    _ = ∏ _ : Fin n, affinity p q :=
      (Fintype.prod_sum (fun (_ : Fin n) (x : A) => Real.sqrt (p x * q x))).symm
    _ = _ := by simp

theorem confusion {p q : A → ℝ} (h : Prob p) (k : Prob q) (n : ℕ) :
    ∑ v, (if copies n p v ≤ copies n q v then copies n p v else 0) ≤ (affinity p q)^n := by
  rw [← powered h k,affinity]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i z
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left z ((valid_copies h n).pos x))
  exact Real.sqrt_nonneg _
end Decision

end ClockNetwork.Intervene.Visibility
