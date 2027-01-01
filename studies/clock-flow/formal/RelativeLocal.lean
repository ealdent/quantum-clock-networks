import ClockFlow.RelativeDegeneracy

/-! Which data observables retain their meaning without touching
the reference? The paired code removes only cross-level entries. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

def here (L : Type*) [DecidableEq L] (A : Obs I) : Obs (L × I) :=
  Matrix.of fun x y => if x.1=y.1 then A x.2 y.2 else 0

def there (I : Type*) [DecidableEq I] (R : Obs L) : Obs (L × I) :=
  Matrix.of fun x y => if x.2=y.2 then R x.1 y.1 else 0

def preserves (e : I → ℝ) (T : Matrix (L × I) I ℂ) :=
  ∀ A, Across e e A → pull T (here L A) = A

theorem sample (c : I → L) (P : Obs (L × I)) (i j : I) :
    pull (pair c) P i j = P (c i,i) (c j,j) := by
  simp [pull,Matrix.mul_apply,pair,mul_ite,ite_mul,apply_ite star]

theorem keep (m : ∀ i, e i = f (c i)) (a : Function.Injective f) :
    preserves e (pair c) := by
  intro A h
  ext i j : 1
  rw [sample]
  by_cases k : c i=c j
  · simp [here,k]
  have n : e i ≠ e j := by rw [m,m]; exact a.ne k
  simp [here,k,h.entry n]

omit [DecidableEq I] [Fintype I] [Fintype L] in
theorem accessed (c : I → L) {A : Obs I}
    (h : Across (matchCharge e f) (matchCharge e f) (here L A)) :
    Across e e A := by
  intro i j n
  have u : e i-f (c i) = e j-f (c i) := h (c i,i) (c i,j) (by simpa [here] using n)
  exact sub_left_inj.mp u

omit [DecidableEq I] [Fintype I] [Fintype L] in
theorem accessible {A : Obs I} (f : L → ℝ) (h : Across e e A) :
    Across (matchCharge e f) (matchCharge e f) (here L A) := by
  intro x y n
  by_cases p : x.1=y.1
  · have b : e x.2=e y.2 := h x.2 y.2 (by simpa [here,p] using n)
    simp [matchCharge,p,b]
  exact False.elim (n (by simp [here,p]))

theorem reference_only (c : I → L) (R : Obs L) (i j : I) :
    pull (pair c) (there I R) i j = if i=j then R (c i) (c j) else 0 := by
  rw [sample]
  rfl

theorem blind_product (c : I → L)
    {A : Obs I} (h : Across e e A) (R : Obs L) :
    Across e e (pull (pair c) (here L A * there I R)) := by
  intro i j w
  by_contra n
  apply w
  rw [sample,Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro k _
  by_cases q : k=j
  · subst k
    simp [here,h.entry n]
  simp [there,q]

end ClockFlow.RelativeCode
