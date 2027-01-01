import SliceHardyBlockBase

/-! # Matrix products act on vectors of history states -/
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def act (A : Matrix ι ι (Op E)) (x : ι → E) (i : ι) := ∑ j, A i j (x j)

theorem act_mul (A B : Matrix ι ι (Op E)) (x : ι → E) :
    act (A*B) x = act A (act B x) := by
  funext i
  simp only [act,Matrix.mul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply,map_sum]
  exact Finset.sum_comm

theorem act_sub (A : Matrix ι ι (Op E)) (x y : ι → E) :
    act A (x-y) = act A x - act A y := by
  funext i
  simp only [Pi.sub_apply,act,map_sub,Finset.sum_sub_distrib]

theorem act_one [DecidableEq ι] (x : ι → E) : act 1 x = x := by
  funext i
  rw [act,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def jap (x : ι → Space) (i : ι) := embed (x i)
def adj (z : ι → H) (i : ι) := (embed.toContinuousLinearMap†) (z i)

omit [Fintype ι] in
theorem adj_jap (x : ι → Space) : adj (jap x) = x := by
  funext i
  change compress embed 1 (x i) = _
  rw [compress_id,ContinuousLinearMap.one_apply]

theorem adj_act (A : Matrix ι ι (Op H)) (x : ι → Space) :
    adj (act A (jap x)) = act (reduce A) x := by
  funext i
  simp only [adj,act,map_sum,jap,reduce_apply,compress_apply]

#print axioms act_mul
#print axioms act_sub
#print axioms act_one
#print axioms adj_jap
#print axioms adj_act

end Hardy

end ADM.Slice
