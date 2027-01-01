import SplitMomentCellLift

/-! # Uniform four-cell bound and improved estimate at an isolated site -/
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

private def weight (j : ℕ) (b : Bool) : Word j Slot → ℝ := if b then damp j else fun _ => 1

private def divisor (j : ℕ) (b : Bool) : ℝ := if b then (count (W.index j))^2 else 1

private theorem weight_nonneg (P : CellBlock j) (b : Bool) : 0 ≤ weighted P (weight j b) := by
  cases b
  · exact (mass_nonneg P).trans_eq (weighted_one P).symm
  exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (damp_nonneg j (P.w i))

private theorem weight_le {B : ℝ} {x : CellSite j} (h : CellBounds B j x) (b : Bool) :
    weighted (whole j x) (weight j b) ≤ B / divisor j b := by
  cases b
  · simpa only [divisor,weight,Bool.false_eq_true,if_false,weighted_one,div_one] using h.whole_mass
  exact h.damped_mass

private theorem lift_four (u v : CellPoly) {B D : ℝ} (hD : 0 < D)
    {x y z w : CellSite j} (hx : CellBounds B j x) (hy : CellBounds B j y)
    (hz : CellBounds B j z) (hw : CellBounds B j w) (a b c d : Bool) (q : ℝ)
    (he : divisor j a * divisor j b * divisor j c * divisor j d = q)
    (h : ∀ l m r s, Admissible x l → Admissible y m → Admissible z r → Admissible w s →
      ‖gram u (((S j Slot).W l * (S j Slot).W m * (S j Slot).W r * (S j Slot).W s) v)‖ ≤
        D * weight j a l * weight j b m * weight j c r * weight j d s) :
    ‖gram u ((cell j x * cell j y * cell j z * cell j w) v)‖ ≤ D * B^4 / q := by
  rw [cell_wick,cell_wick,cell_wick,cell_wick]
  have h₁ := weight_nonneg (whole j x) a
  have h₂ := weight_nonneg (whole j y) b
  have h₃ := weight_nonneg (whole j z) c
  have h₄ := weight_nonneg (whole j w) d
  have hx' := weight_le hx a
  have hy' := weight_le hy b
  have hz' := weight_le hz c
  have hw' := weight_le hw d
  have ha := h₁.trans hx'
  have hb := h₂.trans hy'
  have hc := h₃.trans hz'
  refine (four_bound (S j Slot) (Cloud.test u v) (whole_support j x) (whole_support j y)
    (whole_support j z) (whole_support j w) _ _ _ _ _ h).trans ?_
  calc
    _ ≤ D * (B / divisor j a) * (B / divisor j b) * (B / divisor j c) * (B / divisor j d) := by
      gcongr
    _ = D * B^4 / q := by rw [←he]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

private theorem lengths {l m r : Word j Slot}
    (hl : l.length ≤ 10) (hm : m.length ≤ 10) (hr : r.length ≤ 10) :
    ∀ u ∈ [l,m,r], u.length ≤ 10 := by simp [hl,hm,hr]

private theorem triple_apart {x y z w : CellSite j} {l m r s : Word j Slot}
    (hl : Admissible x l) (hm : Admissible y m) (hr : Admissible z r) (hs : Admissible w s)
    (he : y ∉ overlaps x ∧ z ∉ overlaps x ∧ w ∉ overlaps x) :
    ∀ a ∈ l, ∀ b ∈ [m,r,s].flatten, a.1 ≠ b.1 := by
  intro a ha b hb
  have ht : b ∈ m ∨ b ∈ r ∨ b ∈ s := by simpa using hb
  rcases ht with h | h | h
  · exact apart_words hl hm he.1 a ha b h
  · exact apart_words hl hr he.2.1 a ha b h
  exact apart_words hl hs he.2.2 a ha b h

/-- The same constant works at all cutoffs, in every ordering of the centers,
including coincident sites. The extra decay holds at any isolated position. -/
theorem fourth_cells (u v : CellPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (x y z w : Site (W.index j)),
      ‖gram u ((cell j x * cell j y * cell j z * cell j w) v)‖ ≤ C ∧
      (Isolated x y z w →
        ‖gram u ((cell j x * cell j y * cell j z * cell j w) v)‖ ≤ C / (count (W.index j))^2) := by
  obtain ⟨B,hB,hb⟩ := cell_bounds
  obtain ⟨D,hD,h⟩ := Cloud.ordered_bound u v 4 10
  obtain ⟨E,hE,g⟩ := Cloud.isolated_bound u v 3 10
  refine ⟨max (D*B^4) (E*B^4),by positivity,fun j x y z w => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [←div_one (D*B^4)]
    refine lift_four u v hD (hb j x) (hb j y) (hb j z) (hb j w) false false false false 1
      (by simp [divisor]) ?_
    intro l m r s hl hm hr hs
    simpa only [Cloud.ordered_cons,Cloud.ordered_nil,weight,Bool.false_eq_true,if_false,mul_one,
      mul_assoc] using h j [l,m,r,s] le_rfl (by simp [hl.1,hm.1,hr.1,hs.1])
  intro hi
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have ht := lift_four u v hE (hb j x) (hb j y) (hb j z) (hb j w)
  rcases hi with h₁ | h₂ | h₃ | h₄
  · refine ht true false false false _ (by simp [divisor]) ?_
    intro l m r s hl hm hr hs
    simpa [Cloud.ordered_cons,weight,damp,mul_assoc] using
      g j l [] [m,r,s] hl.1 le_rfl (lengths hm.1 hr.1 hs.1) (triple_apart hl hm hr hs h₁)
  · refine ht false true false false _ (by simp [divisor]) ?_
    intro l m r s hl hm hr hs
    simpa [Cloud.ordered_cons,weight,damp,mul_assoc] using
      g j m [l] [r,s] hm.1 le_rfl (lengths hl.1 hr.1 hs.1) (triple_apart hm hl hr hs h₂)
  · refine ht false false true false _ (by simp [divisor]) ?_
    intro l m r s hl hm hr hs
    simpa [Cloud.ordered_cons,weight,damp,mul_assoc] using
      g j r [l,m] [s] hr.1 le_rfl (lengths hl.1 hm.1 hs.1) (triple_apart hr hl hm hs h₃)
  refine ht false false false true _ (by simp [divisor]) ?_
  intro l m r s hl hm hr hs
  simpa [Cloud.ordered_cons,weight,damp,mul_assoc] using
    g j s [l,m,r] [] hs.1 le_rfl (lengths hl.1 hm.1 hr.1) (triple_apart hs hl hm hr h₄)

#print axioms fourth_cells
end ADM.Split.Moment
