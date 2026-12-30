import ModularTime.FreshDegree
import ModularTime.EndFactor

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {x u : H} {y v : K} {r i n m : ℕ} {l : List (J × Bool)} {a : J}

theorem Fresh.smul (d : Fresh A B i x y) (c : ℝ) :
    Fresh A B i (c • x) (c • y) := by
  intro s hs
  rw [real_inner_smul_right,real_inner_smul_right,← mul_add,d _ hs,mul_zero]

theorem Fresh.split (p : Fresh A B i (x+u) (y+v)) (q : Fresh A B i (x-u) (y-v)) :
    Fresh A B i x y ∧ Fresh A B i u v := by
  constructor <;> intro s hs <;>
    have e := p s hs <;> have f := q s hs <;>
    rw [inner_add_right,inner_add_right] at e <;>
    rw [inner_sub_right,inner_sub_right] at f <;> linarith

theorem Fresh.below (p : Fresh A B (i+1) (refl A a x) (refl B a y)) : Fresh A B i x y := by
  intro s hs
  have e := p (a::s) (by simp; omega)
  simpa only [applyWord,LinearMap.comp_apply,preserve] using e

def Good (A : Lab J H) (B : Lab J K) (r : ℕ) (l : List (J × Bool)) :=
  ∀ i, r ≤ i → Fresh A B i (raw A l i) (raw B l i)

def Rise (A : Lab J H) (B : Lab J K) (r : ℕ) (a : J) (l : List (J × Bool)) :=
  ∀ i, r ≤ i+1 → Fresh A B (i+1) (refl A a (raw A l i)) (refl B a (raw B l i))

theorem parent (p : Good A B r ((a,true)::l)) (q : Good A B r ((a,false)::l)) :
    Good A B (r-1) l ∧ Rise A B r a l := by
  have d (i : ℕ) (h : r ≤ i+1) :
      Fresh A B (i+1) (raw A l (i+1)) (raw B l (i+1)) ∧
      Fresh A B (i+1) (refl A a (raw A l i)) (refl B a (raw B l i)) := by
    have u := p _ h
    have v := q _ h
    simp only [raw,sign,if_true,one_smul,Bool.false_eq_true,if_false,neg_smul,
      ← sub_eq_add_neg] at u v
    exact Fresh.split u v
  exact ⟨fun i h => (d i (by omega)).2.below, fun i h => (d i h).2⟩

/-- The reverse path records the exact degree condition at every
previous transition. No constraint is imposed on unused settings. -/
inductive Trail (A : Lab J H) (B : Lab J K) : ℕ → List (J × Bool) → Prop
  | start {r : ℕ} : Trail A B r []
  | step {r : ℕ} {l : List (J × Bool)} {v : J × Bool}
      (prior : Trail A B (r-1) l) (up : Rise A B r v.1 l) : Trail A B r (v::l)


end ModularTime.Horizon

