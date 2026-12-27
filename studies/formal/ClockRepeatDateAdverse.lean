import Formal.ClockRepeatDateTranslate

/-!
The signed coefficient vector has squared norm 32 times the squared imaginary triangle. Cauchy–Schwarz against its reproducing vector yields the exact upper constant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def reverse (I : Type) : Equiv.Perm (Equiv.Perm I) := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩

theorem bound (a : Rule h d) (y : Equiv.Perm I → ℂ) :
    Complex.normSq (conv d y 1) ≤ 256 * weight y := by
  have e : conv d y 1 = dot d (y ∘ reverse I) := by
    simp only [conv,dot,a.even,mul_one]
    rfl
  have f : weight (y ∘ reverse I) = weight y :=
    Equiv.sum_comp (reverse I) (fun p => Complex.normSq (y p))
  rw [e,← f,← a.cost]
  exact Readout.cauchy d _

theorem mass (a : Rule h d) (b : Pattern F G h c) :
    weight (input F G) = 32*c^2 := by
  rw [show input F G = fun p => 2*Complex.I*(c:ℂ)*h p from funext b,weight_scale,a.size]
  simp only [map_mul,Complex.normSq_I,Complex.normSq_ofReal]
  norm_num
  ring

def price (c : ℝ) := 1/2 + Real.sqrt 2 * |c|/2

theorem upper (a : Rule h d) (b : Pattern F G h c) (f : Normal F) (g : Normal G) (m : Effect T) :
    ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ price c := by
  obtain ⟨R,U,o,k,y⟩ := adverse f g m
  have z : weight (output F G R) ≤ weight (input F G) := contraction o _ _ _ _
  rw [mass a b] at z
  have r := (bound a (output F G R)).trans (mul_le_mul_of_nonneg_left z (by norm_num))
  rw [relation a b o,map_mul,Complex.normSq_neg] at r
  have u : Complex.normSq 32 = 1024 := by norm_num
  rw [u,Complex.normSq_apply] at r
  have e : (output F G R 1).re ≤ 2 * Real.sqrt 2 * |c| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (output F G R 1).im]
  exact ⟨U,k,y.trans (by unfold price;linarith)⟩

end ClockNetwork.RepeatDate
