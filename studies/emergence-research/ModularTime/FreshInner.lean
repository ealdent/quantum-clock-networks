import ModularTime.PolicyTrail

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {r i k : ℕ} {l s : List (J × Bool)} {a : J} {x : H} {y : K}

theorem Fresh.down (d : Fresh A B (i+1) x y) (a : J) :
    Fresh A B i (refl A a x) (refl B a y) := by
  intro t ht
  rw [← refl_sym,← refl_sym]
  exact d (a::t) (by simp; omega)

theorem Fresh.pair (d : Fresh A B i x y) (s : List (J × Bool)) (h : k < i) :
    ⟪raw A s k,x⟫_ℝ + ⟪raw B s k,y⟫_ℝ = 0 := by
  induction s generalizing x y i k with
  | nil =>
    cases k with
    | zero => exact d [] h
    | succ k => simp [raw]
  | cons v s ih =>
    cases k with
    | zero => exact ih d h
    | succ k =>
      cases i with
      | zero => omega
      | succ i =>
        have u := ih d h
        have w := ih (d.down v.1) (Nat.lt_of_succ_lt_succ h)
        simp only [raw,inner_add_left,real_inner_smul_left,refl_sym]
        linear_combination u + sign v.2 * w

def mixed (A : Lab J H) (B : Lab J K) (l s : List (J × Bool)) (i : ℕ) : ℝ :=
  (⟪raw A l i,raw A s i⟫_ℝ + ⟪raw B l i,raw B s i⟫_ℝ)/2

theorem raw_zero (A : Lab J H) (l : List (J × Bool)) : raw A l 0 = A.g := by
  induction l with
  | nil => rfl
  | cons _ _ h => exact h

theorem Rise.pascal (u : Rise A B r a l) (v : Rise A B r a s)
    (b c : Bool) (hi : r ≤ i+1) :
    mixed A B ((a,b)::l) ((a,c)::s) (i+1) =
    mixed A B l s (i+1) + sign b * sign c * mixed A B l s i := by
  have e := (u (i+1) (by omega)).pair s (show i < i+1+1 by omega)
  have f := (v (i+1) (by omega)).pair l (show i < i+1+1 by omega)
  rw [real_inner_comm (refl A _ _) _,real_inner_comm (refl B _ _) _,refl_sym,refl_sym] at e
  rw [← refl_sym,← refl_sym] at f
  simp only [mixed,raw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,preserve]
  linear_combination sign c/2 * e + sign b/2 * f


end ModularTime.Horizon

