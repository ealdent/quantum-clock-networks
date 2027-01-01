import SplitMomentCellPair
import SplitMomentCellFour

/-! # Two-cell covariance and separated-pair control for the full normal density -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

private theorem mixed_pair (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j (x y : CellSite j) (P Q : CellBlock j),
      P.On (Admissible x) → Q.On (Admissible y) →
      ‖gram u ((P.wick (S j Slot) * Q.wick (S j Slot)) v)‖ ≤ D * mass P * mass Q := by
  obtain ⟨D,hD,h⟩ := Cloud.ordered_bound u v 2 10
  refine ⟨D,hD,fun j x y P Q hx hy => ?_⟩
  have h₁ := pair_bound (S j Slot) (Cloud.test u v) hx hy (fun _ => 1) (fun _ => 1) D
    (fun l m hl hm => by
      simpa [Cloud.test_apply] using h j [l,m] le_rfl (by simp [hl.1,hm.1]))
  rwa [Cloud.test_apply,weighted_one,weighted_one] at h₁

/-- In the product, group all terms containing curvature as K U + U (K + U),
preserving the order of the two factors. -/
theorem curvature_error (u v : CellPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (x y : CellSite j),
      ‖gram u ((cell j x * cell j y) v) - gram u ((kineticCell j x * kineticCell j y) v)‖ ≤
        C / (side j:ℝ) := by
  obtain ⟨B,hB,hb⟩ := cell_bounds
  obtain ⟨D,hD,h⟩ := mixed_pair u v
  refine ⟨2*D*B*B,by positivity,fun j x y => ?_⟩
  have h₁ := h j x y _ _ (motion_support j x) (curvature_support j y)
  have h₂ := h j x y _ _ (curvature_support j x) (whole_support j y)
  have he : cell j x * cell j y = kineticCell j x * kineticCell j y +
      ((motion j x).wick (S j Slot) * (curvature j y).wick (S j Slot) +
        (curvature j x).wick (S j Slot) * (whole j y).wick (S j Slot)) := by
    rw [cell_wick,cell_wick,whole,whole,Block.wick_plus,Block.wick_plus,add_mul,mul_add,add_assoc]
    rfl
  rw [he,LinearMap.add_apply,Grid.gram_add_right,add_sub_cancel_left,LinearMap.add_apply,
    Grid.gram_add_right]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  calc
    _ ≤ D * B * (B / (side j:ℝ)) + D * (B / (side j:ℝ)) * B :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hb j x).motion_mass hD.le)
        (hb j y).curvature_mass (mass_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hb j x).curvature_mass hD.le)
          (hb j y).whole_mass (mass_nonneg _) (by positivity))
    _ = _ := by ring

/-- The full two-cell matrix element equals the leading diagonal variance
up to a uniform inverse-side error. Outside the overlap set the whole
matrix element is bounded by the inverse square of the number of sites. -/
theorem second_cells (u v : Grid.Poly Frequency Slot) (V : ℝ)
    (hV : ∀ n (s : Site n),
      gram 1 (((expand n kinetic s).wick (Peak.F n) * (expand n kinetic s).wick (Peak.F n)) 1) =
        (V:ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (x y : Site (W.index j)),
      ‖gram u ((cell j x * cell j y) v) - (if x = y then (V:ℂ) * gram u v else 0)‖ ≤
        C / (side j:ℝ) ∧
      (y ∉ overlaps x → ‖gram u ((cell j x * cell j y) v)‖ ≤ C / (count (W.index j))^2) := by
  obtain ⟨A,hA,ha⟩ := leading_pair u v V hV
  obtain ⟨B,hB,hb⟩ := curvature_error u v
  obtain ⟨D,hD,hd⟩ := separated_pair u v
  refine ⟨max (B+A) D,by positivity,fun j x y => ⟨?_,?_⟩⟩
  · have he := (norm_add_le _ _).trans (add_le_add (hb j x y) (ha j x y))
    rw [sub_add_sub_cancel,←add_div] at he
    exact he.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  intro hy
  exact (hd j x y hy).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms curvature_error
#print axioms second_cells
end ADM.Split.Moment
