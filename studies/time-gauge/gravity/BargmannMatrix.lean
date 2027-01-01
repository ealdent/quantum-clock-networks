import BargmannBase
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Normalized occupation matrix of a coherent kernel -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weight (μ : Multiset ι) : ℝ :=
  Real.sqrt (∏ i : ι, ((μ.count i).factorial : ℝ))

def labels (μ ν : Multiset ι) : List (Label ι) :=
  μ.toList.map (fun i => (i,true)) ++ ν.toList.map (fun i => (i,false))

/-- The empty state is the Fock vacuum. The two arguments are the outgoing
and incoming occupations, in that order. -/
def entry (f : Phase ι → ℂ) (s : ℝ) (μ ν : Multiset ι) : ℂ :=
  jet (labels μ ν) f (origin s) / ((weight μ : ℂ) * (weight ν : ℂ))

theorem weight_pos (μ : Multiset ι) : 0 < weight μ := by
  apply Real.sqrt_pos.mpr
  apply Finset.prod_pos
  intro i _
  exact_mod_cast Nat.factorial_pos _

@[simp] theorem weight_zero : weight (0 : Multiset ι) = 1 := by simp [weight]

@[simp] theorem entry_zero (f : Phase ι → ℂ) (s : ℝ) : entry f s 0 0 = f (origin s) := by
  simp [entry,labels]

#print axioms weight_pos
#print axioms entry_zero

end ADM.Quantum.Bargmann
