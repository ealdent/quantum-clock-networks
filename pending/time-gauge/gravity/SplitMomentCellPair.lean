import SplitMomentCellLift

/-! # The unit-site covariance gives the whole leading pair term -/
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

variable {j : ℕ}

private theorem separate_sites {n : ℕ} {x y : Site n} (he : x ≠ y) :
    gram 1 (((expand n kinetic x).wick (Peak.F n) * (expand n kinetic y).wick (Peak.F n)) 1) =
      0 := by
  have h := pair_bound (Peak.F n) (Cloud.test 1 1)
    (Peak.kinetic_support n x) (Peak.kinetic_support n y) (fun _ => 1) (fun _ => 1) 0
  apply norm_le_zero_iff.mp
  refine le_trans (h ?_) (by simp)
  intro l m hl hm
  have hp : (Peak.F n).Apart l m := by
    intro a ha b hb
    have hne : a.1 ≠ b.1 := by rw [hl.2 a ha,hm.2 b hb]; exact he
    exact ⟨Grid.C_other 1 hne,Grid.C_other 1 hne.symm⟩
  rw [Cloud.test_apply,Family.product_apart _ l m hp]
  cases hL : l with
  | nil => have := hl.1; simp [hL] at this
  | cons a r =>
    rw [List.cons_append,Peak.F,Cloud.vacuum_nonempty]
    simp

theorem site_covariance (V : ℝ)
    (hV : ∀ n (s : Site n),
      gram 1 (((expand n kinetic s).wick (Peak.F n) * (expand n kinetic s).wick (Peak.F n)) 1) =
        (V:ℂ)) {n : ℕ} (x y : Site n) :
    gram 1 (((expand n kinetic x).wick (Peak.F n) * (expand n kinetic y).wick (Peak.F n)) 1) =
      if x = y then (V:ℂ) else 0 := by
  by_cases he : x = y
  · rw [he,if_pos rfl,hV]
  rw [if_neg he]
  exact separate_sites he

def kineticCell (j : ℕ) (x : CellSite j) := (motion j x).wick (S j Slot)

/-- The unit-site scalar survives only on the diagonal. -/
theorem leading_pair (u v : CellPoly) (V : ℝ)
    (hV : ∀ n (s : Site n),
      gram 1 (((expand n kinetic s).wick (Peak.F n) * (expand n kinetic s).wick (Peak.F n)) 1) =
        (V:ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (x y : CellSite j),
      ‖gram u ((kineticCell j x * kineticCell j y) v) -
        (if x = y then (V:ℂ)*gram u v else 0)‖ ≤ C / (side j:ℝ) := by
  obtain ⟨B,hB,hb⟩ := cell_bounds
  obtain ⟨D,hD,h⟩ := Cloud.pair_vacuum u v 10
  refine ⟨D*B*B,by positivity,fun j x y => ?_⟩
  let G := Peak.F (W.index j)
  let R : Grid.Op (CellSite j) Slot →ₗ[ℂ] ℂ := gram u v • Cloud.test 1 1
  have hr (U) : R U = gram 1 (U 1) * gram u v := mul_comm _ _
  have he := pair_compare (S j Slot) G (Cloud.test u v) R
    (motion_support j x) (motion_support j y) (fun _ => 1) (fun _ => 1) (D * (t j)⁻¹)
    (fun l m hl hm => by rw [hr,mul_one,mul_one]; exact h j l m hl.1 hm.1)
  rw [hr,Cloud.test_apply,weighted_one,weighted_one] at he
  have hc : gram 1 (((motion j x).wick G * (motion j y).wick G) 1) =
      if x = y then (V:ℂ) else 0 := site_covariance V hV x y
  rw [hc,ite_mul,zero_mul] at he
  refine he.trans ?_
  have hi := Cloud.t_pos j
  calc
    _ ≤ D * (t j)⁻¹ * B * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb j x).motion_mass (by positivity))
        (hb j y).motion_mass (mass_nonneg _) (by positivity)
    _ = D * B * B / t j := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (side_le_t j)

/-- The gain for a separated pair uses inverse powers at every letter. -/
theorem separated_pair (u v : CellPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (x y : CellSite j), y ∉ overlaps x →
      ‖gram u ((cell j x * cell j y) v)‖ ≤ C / (count (W.index j))^2 := by
  obtain ⟨B,hB,hb⟩ := cell_bounds
  obtain ⟨D,hD,h⟩ := Cloud.isolated_bound u v 1 10
  refine ⟨D*B*B,by positivity,fun j x y hy => ?_⟩
  rw [cell_wick,cell_wick]
  have he := pair_bound (S j Slot) (Cloud.test u v) (whole_support j x) (whole_support j y)
    (damp j) (fun _ => 1) D (fun l m hl hm => by
      have ha : ∀ a ∈ l, ∀ b ∈ [m].flatten, a.1 ≠ b.1 := by
        simpa using apart_words hl hm hy
      simpa [damp,Cloud.test_apply] using h j l [] [m] hl.1 le_rfl (by simp [hm.1]) ha)
  rw [weighted_one,Cloud.test_apply] at he
  refine he.trans ?_
  calc
    _ ≤ D * (B / (count (W.index j))^2) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb j x).damped_mass hD.le)
        (hb j y).whole_mass (mass_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms site_covariance
#print axioms leading_pair
#print axioms separated_pair
end ADM.Split.Moment
