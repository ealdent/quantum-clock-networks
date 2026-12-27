import Formal.ClockSparseCycleAdverse

/-!
For mirror Grams, each opposite pair is a cycle and its inverse. The coefficient norm is twice the absolute imaginary product.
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


def amplitude (F : I → X → ℂ) (p : Equiv.Perm I) := |(loopValue p F).im|

theorem invert (F : I → X → ℂ) (p : Equiv.Perm I) :
    loopValue p⁻¹ F = conj (loopValue p F) := by
  rw [loopValue,loopValue,map_prod,← Equiv.prod_comp p (fun i => dot (F (p⁻¹ i)) (F i))]
  apply prod_congr rfl
  intro i _
  rw [Equiv.Perm.inv_apply_self,dual]

theorem real (h : p*p=1) (F : I → X → ℂ) : (loopValue p F).im = 0 := by
  have a := invert F p
  rw [show p⁻¹=p from inv_eq_of_mul_eq_one_right h] at a
  have b := congrArg Complex.im a
  rw [Complex.conj_im] at b
  linarith

theorem support (k : Mirror F G) (d : p ≠ q) (e : p*q=1)
    (a : ∀ l, l ≠ p → l ≠ q → (loopValue l F).im=0) :
    Sparse (input F G) p q (amplitude F p) := by
  refine ⟨d,?_,?_,?_⟩
  · rw [loops,loops,reflected k,reflected k,
      ← show p⁻¹=q from inv_eq_of_mul_eq_one_right e,invert,starRingEnd_self_apply,neg_sub]
  · rw [loops,reflected k,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im,amplitude,sq_abs]
    exact le_of_eq (by ring)
  · intro l b c
    rw [loops,reflected k,sub_eq_zero]
    exact Complex.ext (by simp) (by simp [a l b c])

def Best (F G : I → X → ℂ) (w : ℝ) : Prop :=
  (∃ M, Fits M ∧ ∀ U, BasisChange U → RayFrame.chance M F G U = w) ∧
  ∀ M, Effect M → ∃ U, BasisChange U ∧ RayFrame.chance M F G U ≤ w

end ClockNetwork.SparseCycle
