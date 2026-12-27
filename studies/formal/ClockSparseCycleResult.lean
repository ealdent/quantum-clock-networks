import Formal.ClockSparseCycleRelabel

/-!
Exact minimax values for an isolated cycle of order three or four. The common labelling may be chosen to display the nontrivial cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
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
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {S : ℝ}


theorem third (f : Normal F) (g : Normal G) (k : Mirror F G)
    (y : Isolated F p) (h : p*p*p=1) :
    Best F G (1/2+amplitude F p/Real.sqrt 3) := by
  have a : 1 ≠ p := fun w => y.distinct (by rw [← w,inv_one])
  have b : p*p=p⁻¹ := (inv_eq_of_mul_eq_one_left h).symm
  refine ⟨rotation f g k h,fun _ m => ?_⟩
  exact triangle f g m (abs_nonneg _) (y.sparse k) a (b ▸ squared y.distinct) b (mul_inv_cancel p)

theorem fourth (f : Normal F) (g : Normal G) (k : Mirror F G)
    (y : Isolated F p) (h : p*p*p*p=1) :
    Best F G (1/2+amplitude F p/2) :=
  ⟨interference f g k p,fun _ m =>
    square f g m (abs_nonneg _) (y.sparse k) (squared y.distinct)
      (inv_eq_of_mul_eq_one_left h).symm (by group)⟩

theorem three_ports (f : Normal F) (g : Normal G) (k : Mirror F G)
    (σ : Equiv.Perm I) (y : Isolated (F ∘ σ) p) (h : p*p*p=1) :
    Best F G (1/2+amplitude (F ∘ σ) p/Real.sqrt 3) := by
  rw [amplitude,← change]
  apply third f g k y.relabel
  rw [← map_mul,← map_mul,h,map_one]

theorem four_ports (f : Normal F) (g : Normal G) (k : Mirror F G)
    (σ : Equiv.Perm I) (y : Isolated (F ∘ σ) p) (h : p*p*p*p=1) :
    Best F G (1/2+amplitude (F ∘ σ) p/2) := by
  rw [amplitude,← change]
  apply fourth f g k y.relabel
  rw [← map_mul,← map_mul,← map_mul,h,map_one]

end ClockNetwork.SparseCycle
