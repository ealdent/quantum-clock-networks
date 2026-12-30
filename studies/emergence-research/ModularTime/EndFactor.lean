import ModularTime.TreeDegree

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


theorem final_zero (A : Lab J H) (l : List (J × Bool)) (v : J × Bool) (x : H) :
    piece A (l++[v]) 0 x = (1/2:ℝ) • piece A l 0 x := by
  induction l with
  | nil => rfl
  | cons a l h =>
    simp only [List.cons_append,piece,LinearMap.smul_apply,h]

theorem final_succ (A : Lab J H) (l : List (J × Bool)) (v : J × Bool) (i : ℕ) (x : H) :
    piece A (l++[v]) (i+1) x =
      (1/2:ℝ) • (piece A l (i+1) x + sign v.2 • refl A v.1 (piece A l i x)) := by
  induction l generalizing i x with
  | nil =>
    cases i <;> simp [piece]
  | cons a l h =>
    cases i <;>
      simp only [List.cons_append,piece,LinearMap.smul_apply,LinearMap.add_apply,
        LinearMap.comp_apply,h,final_zero,map_smul,map_add] <;> module

/-- Unscaled coefficients, stored latest question first to expose
the two child contributions as a sum and a difference. -/
def raw (A : Lab J H) : List (J × Bool) → ℕ → H
  | [], 0 => A.g
  | [], _+1 => 0
  | _::l, 0 => raw A l 0
  | v::l, i+1 => raw A l (i+1) + sign v.2 • refl A v.1 (raw A l i)

theorem raw_scale (A : Lab J H) (l : List (J × Bool)) (i : ℕ) :
    raw A l.reverse i = (2:ℝ)^l.length • piece A l i A.g := by
  induction l using List.reverseRecOn generalizing i with
  | nil =>
    cases i <;> simp [raw,piece]
  | append_singleton l v h =>
    cases i <;>
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,raw,
        h,List.length_append,List.length_singleton,pow_succ,final_zero,final_succ,map_smul]
      <;> module


end ModularTime.Horizon

