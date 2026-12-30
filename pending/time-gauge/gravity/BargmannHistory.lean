import BargmannModel

/-! # Global constraint solutions and local measurable time -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open ScaleQuantum
namespace Model

variable (A : Model ι) {n : ℕ} {r : ℝ}

def prepare (n : ℕ) (r : ℝ) (x : ScaleQuantum.State (A.Basis n)) : A.Physical n :=
  (A.E n r).symm x

theorem prepare_at (n : ℕ) (r : ℝ) (x : ScaleQuantum.State (A.Basis n)) :
    A.prepare n r x r = x := (A.E n r).apply_symm_apply _

theorem norm_prepare (n : ℕ) (r : ℝ) (x : ScaleQuantum.State (A.Basis n)) :
    ‖A.prepare n r x‖ = ‖x‖ := (A.E n r).symm.norm_map _

theorem prepare_apply (n : ℕ) (r : ℝ) (x : ScaleQuantum.State (A.Basis n)) (t : ℝ) :
    A.prepare n r x t = A.U n t r x := by
  rw [← A.evolve n t r (A.prepare n r x),A.prepare_at]

theorem state_sum (ψ : A.Physical n) (t : ℝ) :
    ∑ p, probability p (ψ t) = ‖ψ‖ ^ 2 := by
  rw [probability_sum,← A.read,(A.E n t).norm_map]

theorem has_clock (p q : A.Basis n) (hne : p ≠ q) (h : A.block n r p q ≠ 0) :
    ∃ ψ : A.Physical n, ‖ψ‖ = 1 ∧ probability p (ψ r) = 1/2 ∧
      deriv (fun t => probability p (ψ t)) r ≠ 0 ∧
      ∃ δ > 0, InjOn (fun t => probability p (ψ t)) (Ioo (r-δ) (r+δ)) := by
  obtain ⟨z,_,hu,hd,ε,hε,_,_,hi⟩ :=
    (A.window n).balanced_clock A.moving (mem_univ r) hne h
  refine ⟨A.prepare n r (ScaleQuantum.balanced p q z),(A.norm_prepare ..).trans hu,
    by rw [A.prepare_at,probability_balanced hne],?_,ε,hε,?_⟩
  · simp_rw [prepare_apply,U]
    rwa [((A.window n).balanced_hasDerivAt A.rate (mem_univ r) hne z).deriv]
  · simp_rw [prepare_apply,U]
    exact hi

#print axioms prepare_apply
#print axioms state_sum
#print axioms has_clock

end Model

end ADM.Quantum.Bargmann
