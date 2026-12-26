import Formal.ClockOverlapVisible

/-! An operator version of the classification. A local diagonal
test and the matrix with all local entries equal to one suffice.
The latter is restricted to allowed words on both sides. -/
noncomputable section
namespace ClockNetwork.Overlap.MatrixTest
open Finset Classical ComplexConjugate
variable {V D I : Type}
abbrev Op (V : Type) := V → V → ℂ
def diag (f : V → ℂ) : Op V := fun x y => if x = y then f x else 0
def ask (c : V → I → D) (i : I) (d : D) : Op V :=
  diag (fun x => if c x i = d then 1 else 0)
def mix (R : V → V → Prop) : Op V := fun x y => if R x y then 1 else 0
def Hermitian (M : Op V) := ∀ x y, M x y = conj (M y x)

theorem diagonal_test (c : V → I → D) (i : I) (d : D) : Hermitian (ask c i d) := by
  intro x y
  by_cases t : x = y
  · subst y; simp [ask,diag]
  · simp [ask,diag,t,Ne.symm t]

theorem mixing_test (R : V → V → Prop) (h : ∀ x y, R x y → R y x) : Hermitian (mix R) := by
  intro x y
  have t : R x y ↔ R y x := ⟨h x y,h y x⟩
  simp [mix,t]

variable [Fintype V]
def product (A B : Op V) (x y : V) := ∑ v, A x v * B v y
def Commutes (A B : Op V) := ∀ x y, product A B x y = product B A x y

theorem left (f : V → ℂ) (M : Op V) (x y : V) :
    product (diag f) M x y = f x * M x y := by simp [product,diag,ite_mul]
theorem right (f : V → ℂ) (M : Op V) (x y : V) :
    product M (diag f) x y = M x y * f y := by simp [product,diag,mul_ite]

theorem separates (M : Op V) (c : V → I → D)
    (h : ∀ i d, Commutes M (ask c i d)) {x y : V} (k : M x y ≠ 0) (i : I) :
    c x i = c y i := by
  by_contra ne
  have p := h i (c y i) x y
  rw [ask,right,left] at p
  simp [ne,k] at p

theorem determined (M : Op V) (c : V → I → D)
    (h : ∀ i d, Commutes M (ask c i d))
    (sep : ∀ x y, M x y ≠ 0 → (∀ i, c x i = c y i) → x = y) :
    M = diag (fun x => M x x) := by
  funext x y
  by_cases e : M x y = 0
  · by_cases t : x = y
    · subst y; simp [diag]
    · simp [diag,t,e]
  · rw [sep x y e (separates M c h e)]
    simp [diag]

theorem reads (f : V → ℂ) (c : V → I → D) (i : I) (d : D) :
    Commutes (diag f) (ask c i d) := by
  intro x y
  rw [left,right]
  by_cases e : x = y
  · subst y; exact mul_comm _ _
  · simp [ask,diag,e]

theorem tests (f : V → ℂ) (R : V → V → Prop) :
    Commutes (diag f) (mix R) ↔ ∀ x y, R x y → f x = f y := by
  constructor
  · intro h x y k
    have t := h x y
    rw [left,right] at t
    simpa [mix,k] using t
  · intro h x y
    rw [left,right]
    by_cases k : R x y
    · simp [mix,k,h x y k]
    · simp [mix,k]

theorem all_interactions (f : V → ℂ) (R : V → V → Prop)
    (k : Commutes (diag f) (mix R)) (M : Op V) (support : ∀ x y, M x y ≠ 0 → R x y) :
    Commutes (diag f) M := by
  intro x y
  rw [left,right]
  by_cases t : M x y = 0
  · simp [t]
  · rw [(tests _ _).mp k x y (support x y t),mul_comm]

end ClockNetwork.Overlap.MatrixTest
