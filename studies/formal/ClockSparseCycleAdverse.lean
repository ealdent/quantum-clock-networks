import Formal.ClockSparseCycleTranslate

/-!
Sharp score bounds when only one three-cycle or one four-cycle and its reverse can contribute. No constraint on the joint effect except positivity and normalization.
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


theorem sqrtBound {x S : ℝ} (a : 0 ≤ S) (b : 3*x^2 ≤ 16*S^2) :
    x / 4 ≤ S / Real.sqrt 3 := by
  have t : 0 < Real.sqrt 3 := by positivity
  rw [div_le_div_iff₀ (by norm_num) t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith

theorem triangle (f : Normal F) (g : Normal G) (m : Effect T) (u : 0 ≤ S)
    (h : Sparse (input F G) p q S) (a : 1 ≠ p) (b : 1 ≠ q) (e : p*p=q) (k : p*q=1) :
    ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ 1/2 + S / Real.sqrt 3 := by
  obtain ⟨R,U,o,c,w⟩ := adverse f g m
  have d := triple a b h.distinct (transferThree o (three h a b e k))
  have z : weight (output F G R) ≤ weight (input F G) := contraction o _ _ _ _
  exact ⟨U,c,w.trans (add_le_add le_rfl (sqrtBound u (by linarith [h.mass])))⟩

theorem square {l : Equiv.Perm I} (f : Normal F) (g : Normal G) (m : Effect T) (u : 0 ≤ S)
    (h : Sparse (input F G) p q S) (a : 1 ≠ l) (b : l*p=q) (e : l*q=p) :
    ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ 1/2 + S / 2 := by
  obtain ⟨R,U,o,c,w⟩ := adverse f g m
  have d := pair a (transferTwo o (two h b e))
  have z : weight (output F G R) ≤ weight (input F G) := contraction o _ _ _ _
  have v : (output F G R 1).re ≤ 2*S :=
    le_of_sq_le_sq (by nlinarith [h.mass]) (by positivity)
  exact ⟨U,c,by linarith⟩

end ClockNetwork.SparseCycle
