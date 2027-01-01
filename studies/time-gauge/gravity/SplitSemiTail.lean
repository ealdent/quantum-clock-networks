import SplitSemiTailExpand

/-! # Polynomial amplification of a uniform error on the monomial tests -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
variable {n : ℕ}

theorem treeCost_bound (t : SplitLimit.Tree Slot) :
    ∃ m : ℕ, ∀ᶠ j : ℕ in atTop, 0 ≤ treeCost (W.index j) t ∧
      treeCost (W.index j) t ≤ ((j:ℝ)+1)^m := by
  induction t with
  | leaf e =>
    obtain ⟨m,hm⟩ := mass_grid_bound e
    exact ⟨m,hm.mono fun _ h => ⟨Cost.mass_nonneg _,h⟩⟩
  | fork u v hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    refine ⟨a+b,?_⟩
    filter_upwards [ha,hb] with j p q
    rw [treeCost,pow_add]
    exact ⟨mul_nonneg p.1 q.1,mul_le_mul p.2 q.2 q.1 (p.1.trans p.2)⟩

theorem productCost_bound (w : List (SplitLimit.Tree Slot)) :
    ∃ m : ℕ, ∀ᶠ j : ℕ in atTop, 0 ≤ productCost (W.index j) w ∧
      productCost (W.index j) w ≤ ((j:ℝ)+1)^m := by
  induction w with
  | nil => exact ⟨0,Eventually.of_forall fun _ => by simp [productCost]⟩
  | cons t w ih =>
    obtain ⟨a,ha⟩ := treeCost_bound t
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,?_⟩
    filter_upwards [ha,hb] with j p q
    change 0 ≤ treeCost _ t * productCost _ w ∧ treeCost _ t * productCost _ w ≤ _
    rw [pow_add]
    exact ⟨mul_nonneg p.1 q.1,mul_le_mul p.2 q.2 q.1 (p.1.trans p.2)⟩

/-- The exponent and test level depend only on the fixed expression. In
particular the cutoff threshold is uniform in d, x, v and the tolerance. -/
theorem product_bound (w : List (SplitLimit.Tree Slot)) :
    ∃ m k : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (d : ℝ) (x : Config (W.index j) Slot) (v : CellPoly) (ε : ℝ), 0 < ε →
      (∀ t : Test (W.index j), t.level ≤ k → t.error d x v < ε) →
      ‖Finite.embed (raw w d x v) - (predicted w x:ℂ) • Finite.embed v‖ ≤ ((j:ℝ)+1)^m * ε := by
  obtain ⟨m,hm⟩ := productCost_bound w
  refine ⟨m,productLevel w,?_⟩
  filter_upwards [hm] with j hj
  intro d x v ε hε h
  exact (product_estimate w d x v ε h).trans (mul_le_mul_of_nonneg_right hj.2 hε.le)

#print axioms treeCost_bound
#print axioms productCost_bound
#print axioms product_bound
end ADM.Split.Semi
