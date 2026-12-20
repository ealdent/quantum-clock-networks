import Formal.ClockUnitaryClockBasis

/-!
The transformed unitary is diagonal. Its entries have modulus one, with no nondegeneracy condition on the original spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

theorem off (f : X → ℝ) (h : Matrix.diagonal (fun i => (f i:ℂ)) * (z • (1:Mat X) - D) =
      Complex.I • (z • (1:Mat X) + D)) (i j : X) (p : i ≠ j) : D i j = 0 := by
  have e := congrArg (fun M : Mat X => M i j) h
  simp only [Matrix.diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.one_apply_ne p,smul_eq_mul,mul_zero,zero_sub,zero_add] at e
  have k : (f i:ℂ)+Complex.I ≠ 0 := by
    intro t
    have r := congrArg Complex.im t
    simp at r
  exact (mul_eq_zero.mp (show ((f i:ℂ)+Complex.I) * D i j = 0 by
    linear_combination -e)).resolve_left k

theorem entries (u : BasisChange D) (e : ∀ i j, i ≠ j → D i j = 0) :
    ∃ r : X → ℂ, (∀ i, Complex.normSq (r i) = 1) ∧ D = Matrix.diagonal r := by
  let r (i : X) := D i i
  have w : D = Matrix.diagonal r := by
    ext i j
    by_cases p : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ p,e i j p]
  refine ⟨r,?_,w⟩
  rw [BasisChange,w,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal] at u
  intro i
  have a := congrArg (fun M : Mat X => M i i) u
  simp only [Matrix.diagonal_apply_eq,Pi.star_apply,Complex.star_def,Matrix.one_apply_eq,
    ← Complex.normSq_eq_conj_mul_self] at a
  exact_mod_cast a

theorem diagonal (h : BasisChange U) :
    ∃ (V : Mat X) (r : X → ℂ), BasisChange V ∧ (∀ i, Complex.normSq (r i)=1) ∧
      basis V U = Matrix.diagonal r := by
  obtain ⟨z,H,c,q⟩ := transform h
  obtain ⟨V,f,v,b⟩ := diagonalize c
  have a := transported v q
  rw [b] at a
  have r := UnitaryAverage.compose (UnitaryAverage.compose (CycleMaximum.dual v) h) v
  obtain ⟨y,i,j⟩ := entries r (off f a)
  exact ⟨V,y,v,i,j⟩

end ClockNetwork.UnitaryClock
