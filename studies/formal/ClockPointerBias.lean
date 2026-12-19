import Formal.ClockPointerOptimum

/-!
For fixed marginal biases, independent settings minimize the energy.
This remains true when arbitrary correlations, including entanglement
with the clocks, are allowed in the comparison.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open scoped Real

def marginal (P : Table) (k : Bool) := ∑ l, P k l
def bias (p : ℝ) := 1/2 - √(p * (1-p))
def product (p t : Ket Bool) : Table := fun k l => prob p k * prob t l
def clean (p : Ket Bool) := ∀ k, p.amp k = (√(prob p k) : ℝ)

theorem bias_identity (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) (m : x+y = 1) :
    bias x = (√x - √y)^2 / 2 := by
  rw [bias,show 1-x = y by linarith,Real.sqrt_mul a]
  nlinarith [Real.sq_sqrt a,Real.sq_sqrt b]

theorem two_columns (P : Table) :
    fee P = (∑ l, (√(P true l)-√(P false l))^2)/2 := by
  simp only [fee,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  ring

theorem marginal_fee (P : Table) (h : ∀ k l, 0 ≤ P k l) (m : ∑ k, ∑ l, P k l = 1) :
    bias (marginal P true) ≤ fee P := by
  let v : Bool → Vector Bool := fun k l => (√(P k l) : ℝ)
  have g (k) : weight (v k) = marginal P k := by
    simp only [weight,v,Complex.normSq_ofReal,← sq,Real.sq_sqrt (h _ _),marginal]
  have d := sum_rule (v true) (v false)
  rw [g,g] at d
  rw [Fintype.sum_bool] at m
  rw [bias_identity (marginal P true) (marginal P false) (sum_nonneg fun _ _ => h _ _)
    (sum_nonneg fun _ _ => h _ _) m,two_columns]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [weight,Pi.sub_apply,v,← Complex.ofReal_sub,Complex.normSq_ofReal,← sq] at d
  exact d

theorem prob_sum (p : Ket Bool) : ∑ k, prob p k = 1 := p.unit

theorem factored (p t : Ket Bool) : fee (product p t) = bias (prob p true) := by
  rw [two_columns,bias_identity (prob p true) (prob p false) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (choices p)]
  have f (l) : (√(product p t true l)-√(product p t false l))^2 =
      (√(prob p true)-√(prob p false))^2 * prob t l := by
    rw [product,product,Real.sqrt_mul (show 0 ≤ prob p true from Complex.normSq_nonneg _),
      Real.sqrt_mul (show 0 ≤ prob p false from Complex.normSq_nonneg _),
      ← sub_mul,mul_pow,Real.sq_sqrt (show 0 ≤ prob t l from Complex.normSq_nonneg _)]
  simp only [f,← mul_sum,prob_sum,mul_one]

theorem paired (p t : Ket Bool) : budget (product p t) = bias (prob p true)+bias (prob t true) := by
  have a : transpose (product p t) = product t p := funext fun _ => funext fun _ => mul_comm ..
  rw [budget,a,factored,factored]

theorem coin_clean (p : ℝ) (a : 0 ≤ p) (b : p ≤ 1) : clean (coin p a b) := by
  intro k
  cases k
  · have d : prob (coin p a b) false = 1-p := by linarith [choices (coin p a b),loaded p a b]
    rw [d]; rfl
  rw [loaded]; rfl

theorem clamp_clean (k : Bool) : clean (clamp k) := by
  intro i
  by_cases h : k = i <;> simp [prob,clamp,h]

theorem fair_cost : bias (prob fair true) = 0 := by
  rw [bias_identity (prob fair true) (prob fair false) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    (choices _),uniform,uniform]; norm_num

theorem clamp_cost (k : Bool) : bias (prob (clamp k) true) = 1/2 := by
  cases k <;> simp [prob,bias,clamp]

variable (M : Experiment X) (p t r s : Ket Bool) (u : Vector X)

theorem attainable (a : clean p) (b : clean t) :
    memory M p t r s u = rescale (amplitude (product p t)) (memory M fair fair r s u) := by
  rw [memory,memory,recorded,recorded,← commute_scale]
  congr 1
  funext ⟨i,x⟩ ⟨j,y⟩ z
  simp only [rescale,amplitude,product,preparation,calibrated,fair_amp,Pi.smul_apply,
    smul_eq_mul,a i,b j,Real.sqrt_mul (show 0 ≤ prob p i from Complex.normSq_nonneg _),
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination -2 * (√(prob p i):ℝ) * (√(prob t j):ℝ) * front r x * front s y * u z * half_sq

end ClockNetwork.Notebook
