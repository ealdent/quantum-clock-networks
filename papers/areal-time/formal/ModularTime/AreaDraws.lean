import ModularTime.AreaRisk

/-! Exact moments for independent choices from a finite label distribution.
The bits queried by different draws may be the very same physical bit. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Draws
open Finset
set_option maxHeartbeats 900000

variable {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
variable {r : α → ℝ}

def law (r : α → ℝ) (x : I → α) := ∏ i, r (x i)
def mean (r f : α → ℝ) := ∑ a, r a * f a
def total (f : I → α → ℝ) (x : I → α) := ∑ i, f i (x i)

theorem normalized (I : Type*) [Fintype I] [DecidableEq I] (hr : ∑ a, r a = 1) :
    (∑ x : I → α, law r x) = 1 := by
  have h := Fintype.prod_sum (κ:=fun _ : I => α) (fun _ a => r a)
  simpa [hr,law] using h.symm

theorem product (r : α → ℝ) (f : I → α → ℝ) :
    (∑ x : I → α, law r x * ∏ i, f i (x i)) = ∏ i, mean r (f i) := by
  have h := Fintype.prod_sum (κ:=fun _ : I => α) (fun i a => r a*f i a)
  simpa only [mean,law,prod_mul_distrib] using h.symm

theorem one (hr : ∑ a, r a = 1) (i : I) (f : α → ℝ) :
    (∑ x : I → α, law r x * f (x i)) = mean r f := by
  let g (j : I) (a : α) := if j = i then f a else 1
  have he (j : I) : mean r (g j) = if j = i then mean r f else 1 := by
    by_cases hj : j = i
    · simp [g,hj]
    · simp [mean,g,hj,hr]
  have h := product r g
  simp_rw [he] at h
  simpa [g] using h

theorem two (hr : ∑ a, r a = 1) {i j : I} (hij : i ≠ j) (f g : α → ℝ) :
    (∑ x : I → α, law r x * (f (x i) * g (x j))) = mean r f * mean r g := by
  let p (k : I) (a : α) := (if k = i then f a else 1)*(if k = j then g a else 1)
  have he (k : I) : mean r (p k) =
      (if k = i then mean r f else 1)*(if k = j then mean r g else 1) := by
    by_cases hk : k = i
    · simp [p,hk,hij,mean]
    by_cases hl : k = j
    · simp [p,hl,hij.symm,mean]
    · simp [p,hk,hl,mean,hr]
  have h := product r p
  simp_rw [he] at h
  simp only [p,prod_mul_distrib] at h
  simpa only [Fintype.prod_ite_eq'] using h

theorem first (hr : ∑ a, r a = 1) (f : I → α → ℝ) :
    (∑ x : I → α, law r x * total f x) = ∑ i, mean r (f i) := by
  simp only [total,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => one hr i (f i))

theorem second (hr : ∑ a, r a = 1) (f : I → α → ℝ) :
    (∑ x : I → α, law r x * (total f x)^2) ≤
      (∑ i, mean r (f i))^2 + ∑ i, mean r (fun a => (f i a)^2) := by
  have h (i j : I) :
      (∑ x : I → α, law r x * (f i (x i) * f j (x j))) ≤
      mean r (f i)*mean r (f j) + (if j = i then mean r (fun a => (f i a)^2) else 0) := by
    by_cases he : j = i
    · subst j
      simp only [if_true,← pow_two]
      rw [one hr i (fun a => (f i a)^2)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [if_neg he,add_zero,two hr (Ne.symm he)]
  calc
    _ = ∑ i, ∑ j, ∑ x : I → α, law r x * (f i (x i)*f j (x j)) := by
      simp only [total,pow_two,Finset.sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ i, ∑ j, (mean r (f i)*mean r (f j) +
          (if j = i then mean r (fun a => (f i a)^2) else 0)) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))
    _ = _ := by
      simp [sum_add_distrib,← mul_sum,← sum_mul,pow_two]

theorem centered (hr : ∑ a, r a = 1) (f : I → α → ℝ) (μ : ℝ) :
    (∑ x : I → α, law r x * (total f x - μ)^2) ≤
      ((∑ i, mean r (f i)) - μ)^2 + ∑ i, mean r (fun a => (f i a)^2) := by
  have he : (∑ x : I → α, law r x * (total f x - μ)^2) =
      (∑ x : I → α, law r x * (total f x)^2) -
      2*μ*(∑ x : I → α, law r x * total f x) + μ^2 * ∑ x : I → α, law r x := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [he,normalized I hr,first hr f]
  linarith only [second hr f]

end ModularTime.Gowdy.Design.Draws
