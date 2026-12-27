import Formal.ClockOnsetClock

/-!
An orthogonality rule for all differences of an arbitrary
finite frequency set can be placed before any cutoff.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past

abbrev Nodes (Λ : Finset ℝ) := {p : Λ × Λ // p.1 ≠ p.2}

def diff (Λ : Finset ℝ) (p : Nodes Λ) := p.val.1.val - p.val.2.val

theorem ancient (Λ : Finset ℝ) (z : ℝ) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule (fun i : Λ => i.val) 1 A),
      ∀ i, R.time i < z := by
  have d : Covers (fun i : Λ => i.val) 1 (diff Λ) := by
    intro i j e
    exact ⟨⟨(i,j),e⟩,Or.inl (one_mul _).symm⟩
  have h (g : Nodes Λ) : diff Λ g ≠ 0 :=
    sub_ne_zero.mpr (fun e => g.property (Subtype.ext e))
  obtain ⟨A,f,R,_,_,v⟩ := FiniteDial.finite d h
  let c := z - FiniteDial.length (diff Λ) univ - 1
  refine ⟨A,f,⟨fun i => R.time i + c,R.prob,R.positive,R.total,?_⟩,?_⟩
  · intro i j m
    simp_rw [Onset.shift,← mul_assoc,← sum_mul,R.zero i j m,zero_mul]
  intro i
  change R.time i + c < z
  unfold c
  linarith [(v i).2]

variable {Λ : Finset ℝ} {A : Type} [Fintype A] (R : Rule (fun i : Λ => i.val) 1 A)

theorem integral (x y : Λ) :
    ∑ i, (R.prob i:ℂ) * (rotation x.val (R.time i) * conj (rotation y.val (R.time i))) =
      if x=y then 1 else 0 := by
  by_cases h : x = y <;> simpa [Rule.vector,h] using R.orthogonal 0 x y

end Past

end ClockNetwork.Onset
