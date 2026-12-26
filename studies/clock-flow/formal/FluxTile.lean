import ClockFlow.FluxPinch

/-! A block with imaginary exchange on one pair and equal
diagonal entries on all four cells is separable. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I]

def patch (i j : I) (t : ℝ) (x : I × I) : ℂ :=
  (if x = (i,i) then ((|t| : ℝ) : ℂ) else 0 : ℂ) + (if x = (j,j) then ((|t| : ℝ) : ℂ) else 0 : ℂ) +
  (if x = (i,j) then ((|t| : ℝ) : ℂ) else 0 : ℂ) + (if x = (j,i) then ((|t| : ℝ) : ℂ) else 0 : ℂ)

def tile (i j : I) (t : ℝ) : Double I := Matrix.of fun x y =>
  (if x = y then patch i j t x else 0) +
  (if x = (i,j) ∧ y = (j,i) then Complex.I*t else 0) -
  (if x = (j,i) ∧ y = (i,j) then Complex.I*t else 0)

def split (i j : I) (z : ℂ) (k : I) := if k=i then (1:ℂ) else if k=j then z else 0

theorem tile_zero (i j : I) : tile i j 0 = 0 := by
  ext x y : 1
  simp [tile,patch]

theorem far_tile {i j : I} (t : ℝ) (z : ℂ) (x y : I × I)
    (h : ¬ ((x.1=i ∨ x.1=j) ∧ (x.2=i ∨ x.2=j))) :
    tile i j t x y = (|t| : ℝ) • pinch (product (split i j 1) (split i j z)) x y := by
  have a : x ≠ (i,i) := fun e => h (by rw [e]; simp)
  have b : x ≠ (i,j) := fun e => h (by rw [e]; simp)
  have c : x ≠ (j,i) := fun e => h (by rw [e]; simp)
  have d : x ≠ (j,j) := fun e => h (by rw [e]; simp)
  have u : split i j 1 x.1 * split i j z x.2 = 0 := by
    by_cases w : x.1=i ∨ x.1=j
    · have g := mt (fun k => And.intro w k) h
      push Not at g
      simp [split,g.1,g.2]
    push Not at w
    simp [split,w.1,w.2]
  simp [tile,patch,pinch,product,u,a,b,c,d]

set_option maxHeartbeats 800000 in
theorem tile_eq {i j : I} (ne : i ≠ j) (t : ℝ) :
    tile i j t = |t| • pinch (product (split i j 1)
      (split i j (if 0 ≤ t then Complex.I else -Complex.I))) := by
  ext x y : 1
  by_cases h : (x.1=i ∨ x.1=j) ∧ (x.2=i ∨ x.2=j)
  · by_cases k : y=x ∨ y=x.swap
    · rcases x with ⟨a,b⟩
      change (a=i ∨ a=j) ∧ (b=i ∨ b=j) at h
      rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> rcases k with rfl|rfl <;>
        by_cases u : 0 ≤ t
      all_goals
        simp [tile,patch,pinch,product,split,ne,Ne.symm ne,u,
          abs_of_nonneg,Complex.real_smul,Complex.I_mul_I]
      all_goals try rw [abs_of_neg (lt_of_not_ge u)]
      all_goals push_cast; ring
    have g₁ : ¬ (x=(i,j) ∧ y=(j,i)) := by rintro ⟨rfl,rfl⟩; exact k (Or.inr rfl)
    have g₂ : ¬ (x=(j,i) ∧ y=(i,j)) := by rintro ⟨rfl,rfl⟩; exact k (Or.inr rfl)
    have g₃ : x ≠ y := fun e => k (Or.inl e.symm)
    simp only [tile,pinch,of_apply,smul_apply,if_neg k,if_neg g₁,if_neg g₂,
      if_neg g₃,add_zero,sub_zero,smul_zero]
  exact far_tile t _ x y h

theorem tile_sep [Fintype I] {i j : I} {t : ℝ} (d : i = j → t = 0) :
    Separable (tile i j t) := by
  by_cases h : i=j
  · rw [d h,tile_zero]
    exact Separable.zero
  rw [tile_eq h]
  exact (pinch_product _ _).smul (abs_nonneg t)

end ClockFlow.Flux.Record
