import Formal.ClockWitnessSharpness

/-!
Apply selected phases in any orthonormal family.
The definition acts as the identity on its whole
orthogonal complement and is linear on the full space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable {K : Type} [Fintype K] [DecidableEq K]

open scoped ComplexConjugate
variable (A : Family K X) (f : K → ZMod d)

def gate : Operator X :=
  1 + ∑ i, (phase false (f i) - 1) • Selection.outer (A.vec i)

theorem apply_gate (u : X → ℂ) :
    gate A f u = u + expand A.vec
      (fun i => (phase false (f i) - 1) * dot (A.vec i) u) := by
  rw [gate,LinearMap.add_apply,Module.End.one_apply,LinearMap.sum_apply,expand_eq]
  simp only [LinearMap.smul_apply,Selection.outer_apply,mul_smul]

theorem gate_vec (i : K) :
    gate A f (A.vec i) = phase false (f i) • A.vec i := by
  rw [apply_gate,expand_eq]
  simp only [A.orth,mul_ite,mul_one,mul_zero,ite_smul,zero_smul,sum_ite_eq',
    mem_univ,if_true,sub_smul,one_smul,add_sub_cancel]

theorem gate_coordinate (i : K) (u : X → ℂ) :
    dot (A.vec i) (gate A f u) = phase false (f i) * dot (A.vec i) u := by
  rw [apply_gate,Selection.dot_add_r,A.component]
  ring

theorem untouched (u : X → ℂ) (h : ∀ i, dot (A.vec i) u = 0) : gate A f u = u := by
  simp only [apply_gate,h,mul_zero,expand_eq,zero_smul,sum_const_zero,add_zero]

theorem conserved {G : Operator X} (s : SymmetricOp G)
    (e : K → ℝ) (p : ∀ i, Eigen G (e i) (A.vec i)) : Commute (gate A f) G := by
  rw [gate]
  refine (Commute.one_left _).add_left ?_
  apply Commute.sum_left
  intro i _
  exact (Selection.outer_conserves G s _ _ (p i)).smul_left _

end ClockNetwork.Offset
