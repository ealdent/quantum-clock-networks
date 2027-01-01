import SplitTotalError
import SplitKineticRowBase
import SplitAllCell

/-! # Comparison with a sum of independent kinetic variables at every fixed order -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

def siteMoment (f : R) (k j : ℕ) : ℂ :=
  Cloud.test 1 1 ((∑ x, weight f j x • K (W.index j) x) ^ k)

theorem compare_order (k : ℕ) (f : R) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j,
      ‖gram u (((A f j)^k) v) - siteMoment f k j * gram u v‖ ≤ D / (side j:ℝ) := by
  obtain ⟨B,hB,h⟩ := all_cells k u v
  let p (j : ℕ) (x : Fin k → Site (W.index j)) :=
    Cloud.test u v (List.ofFn fun i => cell j (x i)).prod -
    Cloud.test 1 1 (List.ofFn fun i => K (W.index j) (x i)).prod * gram u v
  obtain ⟨D,hD,hd⟩ := sum_error k f hB p h
  refine ⟨D,hD,fun j => ?_⟩
  rw [←Cloud.test_apply,A_weighted,ordered_test,siteMoment,ordered_test,Finset.sum_mul,
    ←Finset.sum_sub_distrib]
  simpa only [p,mul_sub,mul_assoc] using hd j

theorem transferred (k : ℕ) (f : R) (u v : CellPoly) :
    Tendsto (fun j => gram u (((A f j)^k) v) - siteMoment f k j * gram u v) atTop (𝓝 0) := by
  obtain ⟨D,_,hd⟩ := compare_order k f u v
  have hs : Tendsto (fun j => (side j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wave.Cube.side_tendsto
  exact squeeze_zero_norm hd ((tendsto_const_nhds (x:=D)).div_atTop hs)

#print axioms siteMoment
#print axioms compare_order
#print axioms transferred

end ADM.Split.Moment
