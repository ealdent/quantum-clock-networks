import SliceHardyBlockAct

/-! # An inverse after compression forces the positive metric to preserve the sector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open Pair Shift ContinuousLinearMap
open scoped InnerProduct
variable {ι : Type} [Fintype ι]


variable {A B : Matrix ι ι (Op H)} {z : ι → H}

theorem act_adjoint (hs : ∀ i j, (A i j)† = A j i) (x y : ι → H) :
    ∑ i, ⟪x i,act A y i⟫_ℂ = ∑ i, ⟪act A x i,y i⟫_ℂ := by
  simp only [act,inner_sum,sum_inner,← adjoint_inner_left,hs]
  exact Finset.sum_comm

omit [Fintype ι] in
theorem adj_sub (x y : ι → H) : adj (x-y) = adj x - adj y := by
  funext i
  simp only [adj,Pi.sub_apply,map_sub]

theorem perp (hz : adj z = 0) (v : ι → Space) :
    ∑ i, ⟪z i,jap v i⟫_ℂ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  change ⟪z i,embed.toContinuousLinearMap (v i)⟫_ℂ = 0
  rw [← adjoint_inner_left]
  change ⟪adj z i,v i⟫_ℂ = 0
  rw [hz,Pi.zero_apply,inner_zero_left]

variable [DecidableEq ι]

theorem invariant_block (hA : Definite A) (hs : ∀ i j, (A i j)† = A j i)
    (hab : A * B = 1) (hba : reduce B * reduce A = 1) (x : ι → Space) :
    act A (jap x) = jap (act (reduce A) x) := by
  let v := act (reduce A) x
  let d := act B (jap v) - jap x
  have hd : adj d = 0 := by
    dsimp only [d,v]
    rw [adj_sub,adj_act,adj_jap,← act_mul,hba,act_one,sub_self]
  have he : act A d = jap v - act A (jap x) := by
    rw [show d = _ from rfl,act_sub,← act_mul,hab,act_one]
  have ha : adj (act A d) = 0 := by
    rw [he,adj_sub,adj_jap,adj_act,show v = act (reduce A) x from rfl,sub_self]
  have hp : (∑ i, ⟪d i,act A d i⟫_ℂ) = 0 := by
    rw [he]
    simp only [Pi.sub_apply,inner_sub_right,Finset.sum_sub_distrib]
    rw [perp hd,act_adjoint hs,perp ha,sub_zero]
  have hd0 : d = 0 := hA d (by
    simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re hp)
  rw [hd0,show act A 0 = 0 by funext i; simp [act]] at he
  exact (sub_eq_zero.mp he.symm).symm

#print axioms act_adjoint
#print axioms adj_sub
#print axioms perp
#print axioms invariant_block

end Hardy

end ADM.Slice
