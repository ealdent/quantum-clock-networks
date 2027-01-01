import SplitAllCellMass

/-! # All fixed ordered cell moments with an inverse count for each isolated index -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word ordered)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential


/-- At any fixed order the leading product is the pure kinetic site-vacuum
moment times the external Gram product. The estimate is uniform in cutoff
and center locations. It includes repeated centers and the empty product. -/
theorem all_cells (k : ℕ) (u v : CellPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (x : Fin k → Site (W.index j)),
      ‖gram u ((List.ofFn fun i => cell j (x i)).prod v) -
        gram 1 ((List.ofFn fun i =>
          (expand (W.index j) kinetic (x i)).wick (Peak.F (W.index j))).prod 1) * gram u v‖ ≤
        (C / (side j:ℝ)) * (1 / (count (W.index j))^(Pack.isolates x).card) := by
  obtain ⟨B,hB,hb⟩ := cell_bounds
  obtain ⟨D,hD,h⟩ := all_words k u v
  refine ⟨D * (2*B)^k,by positivity,fun j x => ?_⟩
  have he := lift_ordered (S j Slot).W (retain j) (Cloud.test u v) (reference j u v)
    (fun i => whole j (x i)) (fun i => Admissible (x i)) (fun i => whole_support j (x i))
    (fun i => allowance j (marked x i)) (D / (side j:ℝ)) (h j x)
  have hf (i) : combine (S j Slot).W (whole j (x i)) = cell j (x i) :=
    (cell_wick j (x i)).symm
  simp only [Cloud.test_apply,reference_apply,hf,retain_whole] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (product_mass hB x (fun i => hb j (x i)))
    (by positivity)).trans_eq ?_)
  ring

#print axioms all_cells
end ADM.Split.Moment
