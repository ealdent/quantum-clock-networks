import SplitTangent

/-! # The symbol of the one-pair contraction is the scalar Poisson bracket -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem slots_sum (l : List ι) (u : Finset α) (f : ι → List ι → α → ℝ) :
    slots l (fun a r => ∑ i ∈ u, f a r i) = ∑ i ∈ u, slots l (fun a r => f a r i) := by
  simp only [slots_index]
  exact Finset.sum_comm

theorem tangent_mul (x v w : ι → ℝ) (l m : List ι) :
    tangent x v l * tangent x w m =
    slots l (fun a r => slots m (fun b s => v a * w b * (mono x r * mono x s))) := by
  rw [tangent,tangent,←slots_mul_right]
  apply slots_congr
  intro a r _
  rw [←slots_mul_left]
  apply slots_congr
  intro b s _
  ring

variable [Fintype κ] [DecidableEq κ]

theorem eval_reduce (l m : List (Addr n κ)) (x : Config n κ) :
    (reduce (symp n) l m).eval x = count n * ∑ s : Site n, ∑ j : κ,
      (tangent x (hit (s,j,false)) l * tangent x (hit (s,j,true)) m -
       tangent x (hit (s,j,true)) l * tangent x (hit (s,j,false)) m) := by
  simp only [reduce,eval_per,Block.eval_atom,mono_append,symp_eq,mul_assoc (count n),
    Finset.sum_mul,sub_mul,slots_mul_left,slots_sum,slots_sub,tangent_mul]

#print axioms slots_sum
#print axioms tangent_mul
#print axioms eval_reduce

end ADM.Split
