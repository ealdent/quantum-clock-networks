import Formal.ClockRepeatDateProjection

/-!
For either orientation the fixed projection responds linearly to the signed triangle. Relabel the two outcomes according to the known calibration.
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

def level (h : Equiv.Perm I → ℂ) (F : I → X → ℂ) := ∑ p, h p * loopValue p F

theorem total (a : Rule h d) : ∑ p, d p * h p = 0 := by
  have u : h 1 = 0 := by
    have e := a.odd 1
    rw [inv_one] at e
    linear_combination e / 2
  have v := a.cube 1
  simp only [conv,mul_one,a.odd,mul_neg,sum_neg_distrib,u,mul_zero,neg_eq_zero] at v
  exact v

theorem gap (b : Pattern F G h c) (m : Equiv.Perm I → ℂ) :
    level m F - level m G = (2*Complex.I*(c:ℂ)) * ∑ p, m p * h p := by
  rw [level,level,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sub,← loops,b]
  ring

theorem expectation (F : I → X → ℂ) (h : Equiv.Perm I → ℂ) (u : BasisChange U) :
    dot (tensor (fun i => U *ᵥ F i)) (action X h *ᵥ tensor (fun i => U *ᵥ F i)) =
    level h F := by
  simp only [action,Matrix.sum_mulVec,dot_sum_r,Matrix.smul_mulVec,dot_scale_r,RayFrame.overlap,
    invariant u,level]

theorem value (a : Rule h d) (F : I → X → ℂ) (u : BasisChange U) :
    RayFrame.read (test X h) (view F U) =
      ((2:ℂ)⁻¹ * (-1/32 * level d F + scale * level h F)).re := by
  rw [RayFrame.read,RayFrame.combine,prob_ray]
  change (dot _ (positive (signed X h) *ᵥ tensor (fun i => U *ᵥ F i))).re = _
  rw [positive,square a,signed,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,dot_scale_r,dot_add_r,dot_scale_r,dot_scale_r,expectation F d u,
    expectation F h u]

theorem constant (a : Rule h d) (b : Pattern F G h c) (u : BasisChange U) :
    RayFrame.chance (test X h) F G U = 1/2 + (Real.sqrt 2*c)/2 := by
  have w : (2:ℂ)⁻¹ * (-1/32 * level d F + scale * level h F) -
      2⁻¹ * (-1/32 * level d G + scale * level h G) = ((Real.sqrt 2*c:ℝ):ℂ) := by
    have r := gap b h
    have s := gap b d
    rw [squares a] at r
    rw [total a,mul_zero] at s
    rw [RepeatDate.scale,Complex.ofReal_mul]
    linear_combination (-Complex.I * (Real.sqrt 2 : ℂ) / 16) * r - s / 64 -
      (Real.sqrt 2 : ℂ) * (c:ℂ) * Complex.I_sq
  have y := congrArg Complex.re w
  rw [Complex.sub_re,Complex.ofReal_re] at y
  rw [RayFrame.chance,RayFrame.rate,value a F u,value a G u]
  linarith

theorem optimum (a : Rule h d) (b : Pattern F G h c) (f : Normal F) (g : Normal G) :
    SparseCycle.Best F G (price c) := by
  refine ⟨?_,fun M m => upper a b f g m⟩
  rw [price,← abs_of_nonneg (Real.sqrt_nonneg 2),← abs_mul]
  exact SparseCycle.orient f g (allowed a X) (fun _ => constant a b)

end ClockNetwork.RepeatDate
