import TorusStripeMomentum

/-! # Diagonal component calculus for smooth fields -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

theorem block_delta : (delta : Tensor R) = block 1 1 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_add (a b c d e f : R) :
    block a b c + block d e f = block (a+d) (b+e) (c+f) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem block_sub (a b c d e f : R) :
    block a b c - block d e f = block (a-d) (b-e) (c-f) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem block_weight (r a b c : R) : r • block a b c = block (r*a) (r*b) (r*c) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem block_act (a b c d e f : R) :
    act (block a b c) (block d e f) = block (a*d) (b*e) (c*f) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [act,block,Fin.sum_univ_three]

theorem block_diag (a b c : R) : diag (block a b c) = a+b+c := by rw [← pair_delta,block_trace]

#print axioms block_act

end ADM.Quantum.TorusAtlas.Stripe
