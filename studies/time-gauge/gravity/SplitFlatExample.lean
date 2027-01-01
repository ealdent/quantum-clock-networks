import SplitFlatSharp
import SplitSemiCritical
import SplitMomentScale

/-! # A three-normal trace test can pass while one normal fails on the flat vacuum -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- A fluctuation sequence right at the threshold for the flat normal. -/
def edge (n : ℕ) : ℝ := (Real.sqrt (Real.sqrt (count n) * ((n+1:ℕ):ℝ)^2))⁻¹

theorem edge_pos (n : ℕ) : 0 < edge n := by
  have h := count_pos n
  unfold edge
  positivity

theorem cost_edge (n : ℕ) : cost n (edge n) = 1 := by
  have h := count_pos n
  rw [cost,edge,inv_pow,Real.sq_sqrt (by positivity),mul_assoc,inv_mul_cancel₀ (by positivity)]

theorem cost_ratio (n : ℕ) (d : ℝ) :
    d^2 * count n = cost n d * (Real.sqrt ((n+1:ℕ):ℝ))⁻¹ := by
  have h : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  rw [cost,count,show (((n+1:ℕ):ℝ))^3 = (((n+1:ℕ):ℝ))^2*((n+1:ℕ):ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le]
  field_simp

theorem side_top : Tendsto (fun j => ((W.index j+1:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun j => Nat.le_succ (W.index j)) W.index_top)

theorem edge_critical :
    Tendsto (fun j => Semi.critical j (edge (W.index j))) atTop (𝓝 0) := by
  rw [Semi.critical_zero_iff (Eventually.of_forall fun j => (edge_pos (W.index j)).ne')]
  simp only [cost_ratio,cost_edge,one_mul]
  apply Tendsto.inv_tendsto_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [side_top.eventually (eventually_ge_atTop (b^2))] with j hj
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans (Real.sqrt_le_sqrt hj))

theorem edge_nonzero (j : ℕ) (c : ℂ) :
    prefactor ≤ ‖Finite.embed
      (displacedNormal (W.index j) (edge (W.index j)) 1 - c • (1:Repeat.State))‖ := by
  simpa only [cost_edge,mul_one] using
    lower_scalar (W.index_ge j) (edge (W.index j)) c

theorem fixed_divergence {d : ℝ} (hd : d ≠ 0) (c : ℕ → ℂ) :
    Tendsto (fun j => ‖Finite.embed
      (displacedNormal (W.index j) d 1 - c j • (1:Repeat.State))‖) atTop atTop := by
  have ht : Tendsto (fun j => prefactor * (d^2 * count (W.index j))) atTop atTop :=
    (Moment.count_top.const_mul_atTop (sq_pos_of_ne_zero hd)).const_mul_atTop prefactor_pos
  apply tendsto_atTop_mono _ ht
  intro j
  exact (mul_le_mul_of_nonneg_left (density_le _ _) prefactor_pos.le).trans
    (lower_scalar (W.index_ge _) _ _)

#print axioms edge_pos
#print axioms cost_edge
#print axioms cost_ratio
#print axioms side_top
#print axioms edge_critical
#print axioms edge_nonzero
#print axioms fixed_divergence

end ADM.Split.FlatPair
