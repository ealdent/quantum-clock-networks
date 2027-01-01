import SliceAccuracyBlockEstimate
import SliceAccuracyRoundRepair

/-! # Rounding finite POVMs modulo repeated geometry

First repair the measurement of distinct geometries, then refine its sharp
sectors into the original labels. The estimate is linear in the original
cross-sector product bound, uniformly over Hilbert spaces.
-/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] [DecidableEq σ] {ε δ : ℝ}

variable [Fintype σ] (D : Device ι) (s : ι → σ) (hs : Function.Surjective s)

/-- An explicit operator on the original Hilbert space for each original label. -/
def blockRepair : ι → Op D.H :=
  splitBlocks D s hs (repair (grouped s D.effect))

/-- Given any sufficiently close PVM of geometry groups, refine it to a POVM
on the original labels. Within a group the label effects need not commute. -/
theorem splitBlocks_spec {Q : σ → Op D.H} (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - grouped s D.effect u‖ ≤ ε) :
    let R := splitBlocks D s hs Q
    (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧
    (∑ i, R i = 1) ∧ (∀ i j, s i ≠ s j → R i * R j = 0) ∧
    (∀ u, grouped s R u = Q u) ∧
    ∀ i, ‖R i - D.effect i‖ ≤ 2*Real.sqrt ε + ε :=
  ⟨splitBlocks_self D s hs hq, splitBlocks_pos D s hs hq, splitBlocks_total D s hs hq,
    splitBlocks_orthogonal D s hs hq, splitBlocks_grouped D s hs hq, splitBlocks_close D s hs hq hc⟩

/-- Unlike-geometry product control gives the stronger linear estimate. -/
theorem block_repair_explicit (hd : 0 ≤ δ)
    (hx : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ δ)
    (hc : 4 * (Fintype.card σ:ℝ)^2 * ((Fintype.card ι:ℝ)^2 * δ) < 1) :
    let R := blockRepair D s hs
    (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧
    (∑ i, R i = 1) ∧ (∀ i j, s i ≠ s j → R i * R j = 0) ∧
    (∀ u, grouped s R u = repair (grouped s D.effect) u) ∧
    ∀ i, ‖R i - D.effect i‖ ≤
      (42*(Fintype.card σ:ℝ)*(Fintype.card ι:ℝ)^2 + 2*(Fintype.card ι:ℝ))*δ := by
  obtain ⟨ha,ht,hp,he⟩ := repair_spec (grouped_self D s) (grouped_total D s)
    (mul_nonneg (sq_nonneg _) hd) (grouped_overlap D s hd hx) hc
  have hq : SharpBlocks (repair (grouped s D.effect)) := ⟨ha,ht,hp⟩
  refine ⟨splitBlocks_self D s hs hq, splitBlocks_pos D s hs hq, splitBlocks_total D s hs hq,
    splitBlocks_orthogonal D s hs hq, splitBlocks_grouped D s hs hq, ?_⟩
  intro i
  exact (splitBlocks_linear D s hs hq he hd hx i).trans_eq (by ring)

include hs in
theorem block_repair_spec (hd : 0 ≤ δ)
    (hx : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ δ)
    (hc : 4 * (Fintype.card σ:ℝ)^2 * ((Fintype.card ι:ℝ)^2 * δ) < 1) :
    ∃ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧
      (∑ i, R i = 1) ∧ (∀ i j, s i ≠ s j → R i * R j = 0) ∧
      ∀ i, ‖R i - D.effect i‖ ≤
        (42*(Fintype.card σ:ℝ)*(Fintype.card ι:ℝ)^2 + 2*(Fintype.card ι:ℝ))*δ := by
  obtain ⟨ha,hp,ht,ho,-,he⟩ := block_repair_explicit D s hs hd hx hc
  exact ⟨blockRepair D s hs,ha,hp,ht,ho,he⟩

#print axioms splitBlocks_spec
#print axioms block_repair_explicit
#print axioms block_repair_spec
end ADM.Slice.Accuracy
