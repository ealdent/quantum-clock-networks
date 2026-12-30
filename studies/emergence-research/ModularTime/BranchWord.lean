import ModularTime.TreeDegree

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}

/-- The input moments in the reflection convention. Only the real
parts are used since we work over the underlying real Hilbert spaces. -/
def applyWord (A : Lab J H) : List J → H →ₗ[ℝ] H
  | [] => LinearMap.id
  | i::l => (refl A i).comp (applyWord A l)

def Moments (A : Lab J H) (B : Lab J K) (m : ℕ) : Prop :=
  ∀ l : List J, l.length ≤ m →
    ⟪A.g,applyWord A l A.g⟫_ℝ = ⟪B.g,applyWord B l B.g⟫_ℝ

def Matches (A : Lab J H) (B : Lab J K) (x y : H) (z w : K) (m : ℕ) : Prop :=
  ∀ l : List J, l.length ≤ m → ⟪x,applyWord A l y⟫_ℝ = ⟪z,applyWord B l w⟫_ℝ

variable {m n : ℕ} {x y : H} {z w : K}

theorem applyWord.tail (A : Lab J H) (l : List J) (j : J) (x : H) :
    applyWord A (l++[j]) x = applyWord A l (refl A j x) := by
  induction l with
  | nil => rfl
  | cons i l h => simp only [List.cons_append,applyWord,LinearMap.comp_apply,h]

theorem applyWord.rev (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (C : Lab J U) (a b : U) (l : List J) :
      ⟪b,applyWord C l a⟫_ℝ = ⟪a,applyWord C l.reverse b⟫_ℝ := by
    induction l generalizing b with
    | nil => exact real_inner_comm _ _
    | cons j l h =>
      rw [List.reverse_cons,applyWord.tail,applyWord,LinearMap.comp_apply,← refl_sym,h]

theorem Matches.flip (d : Matches A B x y z w m) :
    Matches A B y x w z m := by
  intro l h
  rw [applyWord.rev H A x y,applyWord.rev K B z w,d _ (by simpa)]

theorem Matches.reflect (d : Matches A B x y z w m) (j : J) (r : n+1 ≤ m) :
    Matches A B (refl A j x) y (refl B j z) w n := by
  intro l h
  rw [refl_sym,refl_sym]
  exact d (j::l) (by simp; omega)

theorem Matches.left (d : Matches A B x y z w m) (l : List (J × Bool))
    (i : ℕ) (e : i+n ≤ m) :
    Matches A B (piece A l i x) y (piece B l i z) w n := by
  induction l generalizing i m x z with
  | nil =>
    intro s v
    cases i with
    | zero => exact d s (by omega)
    | succ => simp [piece]
  | cons j l ih =>
    intro s v
    cases i with
    | zero =>
      rw [piece,piece,LinearMap.smul_apply,LinearMap.smul_apply,
        real_inner_smul_left,real_inner_smul_left,ih d 0 e s v]
    | succ i =>
      have o := d.reflect j.1 (show i+n+1 ≤ m by omega)
      simp only [piece,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.add_apply,
        inner_add_left,real_inner_smul_left,ih d (i+1) e s v,ih o i le_rfl s v]

theorem Matches.at_leaf (d : Matches A B x y z w m) (e : 1 ≤ m) (j : J × Bool × Bool) :
    ⟪x,terminal A j y⟫_ℝ = ⟪z,terminal B j w⟫_ℝ := by
  unfold terminal
  rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_right,real_inner_smul_right]
  congr 1
  split
  · exact d [] (by simp)
  exact d [j.1] e

theorem Moments.cross (d : Moments A B m) (l r : List (J × Bool)) (i j : ℕ)
    (e : i+j < m) (v : J × Bool × Bool) :
    ⟪piece A l i A.g,terminal A v (piece A r j A.g)⟫_ℝ =
    ⟪piece B l i B.g,terminal B v (piece B r j B.g)⟫_ℝ := by
  have h : Matches A B A.g A.g B.g B.g m := d
  have k := h.left l i (n := j+1) (by omega)
  exact (k.flip.left r j le_rfl).flip.at_leaf le_rfl v

end ModularTime.Horizon

