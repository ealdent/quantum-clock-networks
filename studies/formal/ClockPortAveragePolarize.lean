import Formal.ClockPortAverageSigns

/-!
The symmetrized product of arbitrary one-port matrices commutes with every invariant test. A sign identity avoids restrictions on the number of modes or ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}

theorem polarization (w : I → I → ℂ) :
    ∑ s : I → Bool, parity s * ∏ i, (∑ j, sign s j * w i j) =
      (Fintype.card (I → Bool) : ℂ) * ∑ p : Equiv.Perm I, ∏ i, w i (p i) := by
  simp only [Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  have r (u : I → I) :
      ∑ s : I → Bool, parity s * ((∏ i, sign s (u i)) * ∏ i, w i (u i)) =
        factor u * ∏ i, w i (u i) := by
    rw [factor,sum_mul]
    simp only [mul_assoc]
  simp only [r]
  symm
  refine Fintype.sum_of_injective (fun p : Equiv.Perm I => fun i => p i)
    (fun _ _ e => Equiv.ext (congrFun e)) _ _ ?_ ?_
  · intro f h
    have q : ¬ Function.Surjective f := by
      intro k
      exact h ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr k,k⟩,rfl⟩
    rw [absent q,zero_mul]
  intro p
  rw [present p]

def sym (M : I → Mat X) :=
  ∑ p : Equiv.Perm I, RayFrame.joint (fun i => M (p i))

omit [Fintype X] in
theorem polarization_matrix (M : I → Mat X) :
    ∑ s : I → Bool, parity s • power I (∑ j, sign s j • M j) =
      (Fintype.card (I → Bool) : ℂ) • sym M := by
  ext x y
  simp only [sym,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,power,RayFrame.joint]
  exact polarization (fun i j => M j (x i) (y i))

theorem symmetric (h : Fixed (group X I) R) (M : I → Mat X) :
    Commute (sym M) R := by
  have r : Commute ((Fintype.card (I → Bool) : ℂ) • sym M) R := by
    rw [← polarization_matrix]
    change _ * _ = _ * _
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => ((linear h _).smul_left _).eq
  have a : (Fintype.card (I → Bool) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ * _ = _ * _ at r ⊢
  rw [Matrix.smul_mul,Matrix.mul_smul] at r
  exact smul_right_injective _ a r

end ClockNetwork.PortAverage
