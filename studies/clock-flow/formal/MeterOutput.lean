import ClockFlow.MeterReflection

/-! The pointer has one new blank level. Output channel labels
carry charges which compensate their individual shifts. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
variable {I L : Type*}

abbrev Joint (I L : Type*) := Option L × I

def Simple (e : I → ℝ) (cost : L → ℝ) (K : L → Obs I) :=
  ∀ l a b, K l a b ≠ 0 → cost l + e a = e b

def Complete [Fintype I] [Fintype L] [DecidableEq I] (K : L → Obs I) :=
  ∑ l, (K l)ᴴ * K l = 1

def zeroCost (cost : L → ℝ) : Option L → ℝ
  | none => 0
  | some l => cost l

def total (e : I → ℝ) (f : L → ℝ) (x : L × I) := f x.1 + e x.2

def blank (I L : Type*) [DecidableEq I] : Matrix (Joint I L) I ℂ :=
  Matrix.of fun x i => match x.1 with
    | none => (1 : Obs I) x.2 i
    | some _ => 0

def output (K : L → Obs I) : Matrix (Joint I L) I ℂ :=
  Matrix.of fun x i => match x.1 with
    | none => 0
    | some l => K l x.2 i

variable {e : I → ℝ} {cost : L → ℝ} {K : L → Obs I}

theorem carried (h : Simple e cost K) :
    Across e (total e (zeroCost cost)) (output K) := by
  rintro ⟨_|l,a⟩ i n
  · exact False.elim (n rfl)
  exact h l a i n

variable [DecidableEq I]

theorem initial (e : I → ℝ) (cost : L → ℝ) :
    Across e (total e (zeroCost cost)) (blank I L) := by
  rintro ⟨_|l,a⟩ i n
  · by_cases d : a=i
    · subst a
      exact zero_add _
    exact False.elim (n (one_apply_ne d))
  exact False.elim (n rfl)

variable [Fintype I] [Fintype L]

theorem images (h : Complete K) : Images (blank I L) (output K) := by
  constructor
  · ext a b : 1
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option]
    simp [blank,one_apply,apply_ite star,eq_comm]
  · ext a b : 1
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option]
    have f : (∑ l, (K l)ᴴ * K l) a b = (1 : Obs I) a b := by rw [h]
    simpa [Matrix.sum_apply,Matrix.mul_apply,output] using f
  ext a b : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option]
  simp [blank,output]

variable [DecidableEq L]

def apparatus (K : L → Obs I) : Obs (Joint I L) := reflect (blank I L) (output K)

theorem dilation (h : Complete K) (law : Simple e cost K) :
    let U := apparatus K
    let E := total e (zeroCost cost)
    Reversible U ∧ U * U = 1 ∧ Across E E U ∧
    (∀ l a b, U (some l,a) (none,b) = K l a b) ∧ ∀ a b, U (none,a) (none,b) = 0 := by
  have r := images h
  refine ⟨r.reversible,r.square,conserved (initial e cost) (carried law),?_⟩
  have t (x : Joint I L) (b : I) : apparatus K x (none,b) = output K x b := by
    have v := congrArg (fun M : Matrix (Joint I L) I ℂ => M x b) r.takes
    simpa [apparatus,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,blank,
      one_apply] using v
  exact ⟨fun l a b => t (some l,a) b,fun a b => t (none,a) b⟩

end ClockFlow.Meter
