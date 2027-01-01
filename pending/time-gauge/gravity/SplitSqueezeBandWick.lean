import SplitSqueezeBand

/-! # Exact ordered operator, before acting on any vector -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}

theorem split_wick (n : ℕ) (d r : ℝ) :
    (grid n (normal 1)).wick (system n d r) =
      (r:ℂ)^2 • (grid n kinetic).wick (Semi.displaced (Fock n) (diagStep n) d) +
        (grid n potential).wick (Semi.displaced (Fock n) (diagStep n) d) := by
  have h : (grid n (normal 1)).wick (system n d r) =
      (grid n kinetic).wick (system n d r) + (grid n potential).wick (system n d r) := by
    rw [←Block.wick_plus]
    apply wick_ext
    intro v
    simp only [grid,normal,Block.eval_plus,Block.eval_collect,Block.eval_scale,expand,
      Block.eval_prod,Block.eval_atom,mono,List.map_nil,List.prod_nil,sample,map_one,one_mul,
      mul_one,Finset.sum_add_distrib,mul_add]
  rw [h,scaled_grid d r kinetic (r^2) (fun x => scalesK x r),
    scaled_grid d r potential 1 (fun x => scalesV x r),Complex.ofReal_one,one_smul,
    Complex.ofReal_pow]

theorem rebuild (j : ℕ) (d r : ℝ) :
    (grid (W.index j) (normal 1)).wick (system _ d r) =
      (count (W.index j):ℂ)⁻¹ • ∑ x : Stage j, (block j d r x).wick (Cloud.S j Slot) := by
  let n := W.index j
  have hk := tail_wick (j:=j) (expand n kinetic) d kinetic_degree (kinetic_zero n) kinetic_linear
  have hp := tail_wick (j:=j) (expand n potential) d potential_degree (potential_zero n) potential_linear
  rw [split_wick]
  simp only [block,Block.wick_plus,Block.wick_scale,Finset.sum_add_distrib,
    ←Finset.smul_sum,Complex.ofReal_pow,grid,Block.wick_collect,Complex.ofReal_inv]
  rw [hk,hp,smul_add,smul_comm]

#print axioms split_wick
#print axioms rebuild

end ADM.Split.Squeeze.Band
