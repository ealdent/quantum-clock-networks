import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Algebraic trace, only on the finite-rank part of a Hessian.
No trace of the identity on an infinite-dimensional space is used.
The finite sums stabilize for every algebraic basis. -/
noncomputable section
open Filter Module
namespace Wheeler
variable {P V : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup V] [Module ℝ V]

def TraceAt (A : P →ₗ[ℝ] V) (T : V →ₗ[ℝ] P) (z : ℝ) : Prop :=
  ∀ (ι : Type) (b : Basis ι ℝ P), ∀ᶠ s : Finset ι in atTop,
    ∑ i ∈ s, b.coord i (T (A (b i))) = z

variable {A : P →ₗ[ℝ] V} {S T : V →ₗ[ℝ] P} {z t : ℝ}

theorem TraceAt.unique (h : TraceAt A T z) (j : TraceAt A T t) : z = t := by
  classical
  let b := Module.Free.chooseBasis ℝ P
  obtain ⟨_,hs,hj⟩ := ((h _ b).and (j _ b)).exists
  exact hs.symm.trans hj

theorem TraceAt.zero (A : P →ₗ[ℝ] V) : TraceAt A 0 0 := by
  intro ι b
  exact Eventually.of_forall fun _ => by simp

theorem TraceAt.add (h : TraceAt A S z) (j : TraceAt A T t) : TraceAt A (S+T) (z+t) := by
  intro ι b
  filter_upwards [h _ b, j _ b] with s hs hj
  simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib, hs, hj]

theorem TraceAt.smul (h : TraceAt A T t) (c : ℝ) : TraceAt A (c • T) (c*t) := by
  intro ι b
  filter_upwards [h _ b] with s hs
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum, hs]

theorem TraceAt.one (A : P →ₗ[ℝ] V) (L : V →ₗ[ℝ] ℝ) (p : P) :
    TraceAt A (L.smulRight p) (L (A p)) := by
  classical
  intro ι b
  filter_upwards [eventually_ge_atTop (b.repr p).support] with s hs
  have he := b.linearCombination_repr p
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hs (fun i a => a • b i) (by intros; simp)] at he
  have h' := congrArg (fun v => L (A v)) he
  simp only [map_sum, map_smul, smul_eq_mul] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun i _ => by
    simp only [LinearMap.smulRight_apply, map_smul, smul_eq_mul, Basis.coord_apply]
    ring

#print axioms TraceAt.unique
#print axioms TraceAt.one
end Wheeler
