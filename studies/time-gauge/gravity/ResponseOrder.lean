import ResponseVertical

/-! # How many metric commutators can survive -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- Order through the metric variables alone. Scalar differential order
is unrestricted, including at order zero. -/
def Degree : ℕ → Op → Prop
  | 0,A => ∀ ⦃a⦄, Geometry a → br A (mult a) = 0
  | n+1,A => ∀ ⦃a⦄, Geometry a → Degree n (br A (mult a))

variable {n : ℕ} {A B : Op}

theorem Degree.add (h : Degree n A) (j : Degree n B) : Degree n (A+B) := by
  induction n generalizing A B with
  | zero =>
    intro a ha
    rw [left_add,h ha,j ha,zero_add]
  | succ n ih =>
    intro a ha
    rw [left_add]
    exact ih (h ha) (j ha)

theorem Degree.smul (h : Degree n A) (z : ℂ) : Degree n (z • A) := by
  induction n generalizing A with
  | zero =>
    intro a ha
    rw [left_smul,h ha,smul_zero]
  | succ n ih =>
    intro a ha
    rw [left_smul]
    exact ih (h ha)

theorem Degree.neg (h : Degree n A) : Degree n (-A) := by
  have e := h.smul (-1)
  rw [show (-1:ℂ) • A = -A from neg_one_smul ℂ A] at e
  exact e

theorem Degree.zero (n : ℕ) : Degree n 0 := by
  induction n with
  | zero => exact fun _ _ => left_zero _
  | succ _ ih =>
    intro a _
    rw [left_zero]
    exact ih

theorem Degree.multiplier (a : L) : Degree 0 (mult a) := fun _ _ => br_mult _ _

theorem Degree.weaken (h : Degree n A) : Degree (n+1) A := by
  induction n generalizing A with
  | zero =>
    intro a ha
    rw [h ha]
    exact zero _
  | succ n ih => exact fun _ ha => ih (h ha)

theorem Degree.lower (h : Degree (n+1) A) {a : L} (ha : Geometry a) :
    Degree n (br (mult a) A) := by
  rw [skew]
  exact (h ha).neg

/-- This operator differentiates the metric-only multiplication
algebra into itself, up to a complex scalar. -/
def First (B : Op) :=
  ∀ ⦃a⦄, Geometry a → ∃ c : ℂ, ∃ b : L, Geometry b ∧ br B (mult a) = c • mult b

theorem Degree.first (h : Degree n A) (hb : First B) : Degree n (br B A) := by
  induction n generalizing A with
  | zero =>
    intro a ha
    obtain ⟨c,b,k,e⟩ := hb ha
    rw [jacobi,e,left_smul,skew (mult b),h k,show -(0:Op) = 0 by abel,smul_zero,h ha,right_zero,add_zero]
  | succ n ih =>
    intro a ha
    obtain ⟨c,b,k,e⟩ := hb ha
    rw [jacobi,e,left_smul]
    exact ((h.lower k).smul c).add (ih (h ha))

theorem Degree.preserve (h : Degree n A) (hb : Degree 0 B) : Degree n (br B A) := by
  apply h.first
  intro a ha
  exact ⟨0,a,ha,by rw [hb ha,zero_smul]⟩

/-- A second-order operator whose double metric commutators are
metric multipliers raises the degree of a bracket by at most one. -/
theorem Degree.second (h : Degree n A)
    (hb : ∀ ⦃a⦄, Geometry a → First (br B (mult a))) : Degree (n+1) (br B A) := by
  induction n generalizing A with
  | zero =>
    intro a ha
    rw [jacobi,h ha,right_zero,add_zero]
    exact h.first (hb ha)
  | succ n ih =>
    intro a ha
    rw [jacobi]
    exact (h.first (hb ha)).add (ih (h ha))

#print axioms Degree.add
#print axioms Degree.smul
#print axioms Degree.lower
#print axioms Degree.first
#print axioms Degree.preserve
#print axioms Degree.second

end ADM.Quantum.Response
