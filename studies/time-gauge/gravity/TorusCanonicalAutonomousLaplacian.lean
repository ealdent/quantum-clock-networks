import TorusCanonicalAutonomousCube
/-! # The cube constraint acts as a graph Laplacian on legitimate records -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {d : ℕ}

def toggle (i : Fin d) (S : Face d) := if i ∈ S then S.erase i else insert i S

theorem toggle_twice (i : Fin d) (S : Face d) : toggle i (toggle i S) = S := by
  by_cases hi : i ∈ S
  · simp [toggle,hi,Finset.insert_erase hi]
  · simp [toggle,hi]

theorem toggle_sum (i : Fin d) (f : Face d → ℂ) : ∑ S, f (toggle i S) = ∑ S, f S :=
  Fintype.sum_equiv (Function.Involutive.toPerm (toggle i) (toggle_twice i)) _ _ fun _ => rfl

def laplace (u : Face d → ℂ) (S : Face d) : ℂ := ∑ i, (u S - u (toggle i S))

theorem edge_sum (u v : Face d → ℂ) :
    ∑ e : Face d × Fin d,
      (u (insert e.2 e.1)-u (e.1.erase e.2)) * (v (insert e.2 e.1)-v (e.1.erase e.2)) =
      ∑ S, 2 * laplace u S * v S := by
  let f := fun (i : Fin d) S => (u S-u (toggle i S))*v S
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [laplace,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ S, (f i S + f i (toggle i S)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [f]
      rw [toggle_twice]
      by_cases hi : i ∈ S
      · rw [toggle,if_pos hi,Finset.insert_eq_of_mem hi]
        ring
      · rw [toggle,if_neg hi,Finset.erase_eq_of_notMem hi]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib,toggle_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by unfold f; ring

#print axioms toggle_twice
#print axioms toggle_sum
#print axioms edge_sum

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
