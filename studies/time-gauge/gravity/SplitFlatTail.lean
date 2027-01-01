import SplitFlatLower
import SplitFlatEnergyAffine
import SplitFlatCancel

/-! # A uniform bound after cancelling the first two degrees -/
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

def value (n : ℕ) (d : ℝ) (e : E) : Repeat.State :=
  (grid n e).wick (Semi.displaced (Fock n) (diagStep n) d) 1

theorem unweighted (n : ℕ) (d : ℝ) :
    displacedNormal n d 1 = value n d kinetic + value n d potential := by
  have h : displacedNormal n d = (grid n kinetic).wick (Semi.displaced (Fock n) (diagStep n) d) +
      (grid n potential).wick (Semi.displaced (Fock n) (diagStep n) d) := by
    rw [displacedNormal,←Block.wick_plus]
    apply wick_ext
    intro v
    simp only [grid,normal,Block.eval_plus,Block.eval_collect,Block.eval_scale,expand,
      Block.eval_prod,Block.eval_atom,mono, List.map_nil,List.prod_nil,sample,map_one,one_mul,
      mul_one,Finset.sum_add_distrib,mul_add]
  rw [h,LinearMap.add_apply]
  rfl

theorem flat_bound (a : Addr n Slot) : |diagStep n a| ≤ 1 := by
  simp only [diagStep,delta]
  split_ifs <;> norm_num


theorem value_bound {K : ℕ} {b d : ℝ} (e : E)
    (hd : d^2 * count n ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ x : Cell n, Cost.mass (expand n e x) ≤ b)
    (hg : ∀ x : Cell n, (expand n e x).Degree K)
    (hs : ∀ x : Cell n, (expand n e x).On (Cost.localWords x))
    (hz : ∑ x : Cell n, (expand n e x).eval (diagStep n) = 0)
    (hl : ∀ v : Raw n, ∑ x : Cell n, (traced v (expand n e x)).eval (diagStep n) = 0) :
    ‖Finite.embed (value n d e)‖ ≤
      tailConst 2 (Ico 2 (K+1)) * Real.sqrt (count n) * d^2 * (2^K * b) := by
  rw [value,grid,Block.wick_scale,Block.wick_collect,Complex.ofReal_inv,
    LinearMap.smul_apply,LinearMap.sum_apply]
  exact average_displaced_bound (expand n e) (diagStep n) flat_bound hd hb hm
    (fun x => on_degree (hg x)) hs hz hl

#print axioms unweighted
#print axioms flat_bound
#print axioms value_bound

end ADM.Split.FlatPair
