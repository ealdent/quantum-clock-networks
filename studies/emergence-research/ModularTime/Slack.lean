import ModularTime.SharpSignal

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Extra

def onMore (y : I → ℝ) (s : ℝ) (i : Option I) : ℝ :=
  i.elim s (energy y (s+s))

def shares (q : I → ℝ) (i : Option I) : ℝ :=
  i.elim (1/2) (fun j => q j/2)

def mixed (y : I → ℝ) (s b a : ℝ) (i : Option I) : ℝ :=
  i.elim a (fun j => b * card (energy y (s+s)) j - a * card (energy y s) j)

def price (y q : I → ℝ) (s b a : ℝ) :=
  ∑ i, mixed y s b a i ^ 2 / shares q i

variable {o : I} {y q : I → ℝ} {s a b : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem inject (j : Function.Injective y) (p : ∀ i, 0 ≤ y i) (h : 0 < s) :
    Function.Injective (onMore y s) := by
  have k (i) : s < s+s+y i := by linarith [p i]
  rintro (_|i) (_|l) e
  · rfl
  · exact False.elim ((k l).ne e)
  · exact False.elim ((k i).ne' e)
  exact congrArg some (distinct j _ e)

omit [Fintype I] [DecidableEq I] in
theorem positive (p : ∀ i, 0 ≤ y i) (h : 0 < s) (i : Option I) :
    0 < onMore y s i := by
  cases i with
  | none => exact h
  | some i => exact add_pos_of_pos_of_nonneg (add_pos h h) (p i)

omit [Fintype I] [DecidableEq I] in
theorem higher (p : ∀ i, 0 ≤ y i) (h : 0 < s) (i : Option I) (m : i ≠ none) :
    onMore y s none < onMore y s i := by
  cases i with
  | none => contradiction
  | some i => change s < s+s+y i; linarith [p i]

omit [DecidableEq I] in
theorem budgets (p : ∀ i, 0 < q i) (n : ∑ i, q i = 1) :
    (∀ i, 0 < shares q i) ∧ ∑ i, shares q i = 1 := by
  constructor
  · rintro (_|i)
    · norm_num [shares]
    exact half_pos (p i)
  rw [Fintype.sum_option]
  simp only [shares,Option.elim_none,Option.elim_some,div_eq_mul_inv,← sum_mul,n]
  norm_num

theorem missed (j : Function.Injective y) {k : ℕ} (r : k < Fintype.card I) :
    ∑ i, mixed y s b a i * onMore y s i ^ k = b * 0^k := by
  have u := at_zero (distinct j (s+s)) (g := X^k) (by simpa using r)
  have w := at_zero (distinct j s) (g := (X+C s)^k)
    (by rwa [natDegree_pow,natDegree_X_add_C,mul_one])
  simp only [eval_pow,eval_add,eval_X,eval_C,zero_add] at u w
  have h (i : I) : energy y s i + s = energy y (s+s) i := by unfold energy;ring
  simp_rw [h] at w
  rw [Fintype.sum_option]
  simp only [mixed,onMore,Option.elim_none,Option.elim_some,sub_mul,mul_assoc,
    sum_sub_distrib,← mul_sum,u,w]
  ring

end Extra

end ModularTime.Krylov
end
