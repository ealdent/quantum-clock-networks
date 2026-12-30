import ModularTime.Rows

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}

/-- A deterministic policy. The leaf contains the last setting and
the two signs of an arbitrary binary decision on the full transcript. -/
inductive Policy (J : Type*) : ℕ → Type _
  | last (j : J) (yes no : Bool) : Policy J 0
  | split {n : ℕ} (j : J) (yes no : Policy J n) : Policy J (n+1)

abbrev History (n : ℕ) := Fin n → Bool

def itinerary : {n : ℕ} → Policy J n → History n → List (J × Bool)
  | _, .last _ _ _, _ => []
  | _, .split j p q, h => (j,h 0) :: itinerary (if h 0 then p else q) (Fin.tail h)

def leaf : {n : ℕ} → Policy J n → History n → J × Bool × Bool
  | _, .last i a b, _ => (i,a,b)
  | _, .split _ p q, h => leaf (if h 0 then p else q) (Fin.tail h)

theorem itinerary_length {n : ℕ} (p : Policy J n) (h : History n) :
    (itinerary p h).length = n := by
  induction p with
  | last => rfl
  | split j p q u v =>
    simp only [itinerary,List.length_cons]
    split <;> simp only [u,v]

def sign (b : Bool) : ℝ := if b then 1 else -1

def refl (A : Lab J H) (j : J) : H →ₗ[ℝ] H :=
  (2:ℝ) • (A.P j).toLinearMap - LinearMap.id

theorem refl_apply (A : Lab J H) (j : J) (x : H) :
    refl A j x = (2:ℝ) • A.P j x - x := rfl

theorem refl_sym (A : Lab J H) (j : J) (x y : H) :
    ⟪refl A j x,y⟫_ℝ = ⟪x,refl A j y⟫_ℝ := by
  rw [refl_apply,refl_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,A.sym]

theorem involution (A : Lab J H) (j : J) (x : H) :
    refl A j (refl A j x) = x := by
  rw [refl_apply,refl_apply,map_sub,map_smul,A.square]
  module

theorem preserve (A : Lab J H) (j : J) (x y : H) :
    ⟪refl A j x,refl A j y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [refl_sym,involution]

def terminal (A : Lab J H) (j : J × Bool × Bool) : H →ₗ[ℝ] H :=
  sign j.2.1 • (if j.2.1 = j.2.2 then LinearMap.id else refl A j.1)

theorem terminal_norm (A : Lab J H) (j : J × Bool × Bool) (x : H) :
    ⟪terminal A j x,terminal A j x⟫_ℝ = ⟪x,x⟫_ℝ := by
  obtain ⟨i,a,b⟩ := j
  cases a <;> cases b <;> simp [terminal,sign,preserve]

theorem terminal_score (A : Lab J H) (j : J × Bool × Bool) (x : H) :
    ⟪x,terminal A j x⟫_ℝ =
      sign j.2.1 * ‖A.ask j.1 true x‖^2 + sign j.2.2 * ‖A.ask j.1 false x‖^2 := by
  obtain ⟨i,a,b⟩ := j
  have u : ⟪x,A.P i x⟫_ℝ = ‖A.P i x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,A.idemp]
  cases a <;> cases b <;>
    simp [terminal,sign,Lab.ask,refl_apply,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,u] <;> ring

end ModularTime.Horizon

