import Formal.ClockPhaseCodeShannon
import Formal.ClockWindowCertRobust

/-!
A real system for a prescribed point mass at zero. One row
normalizes the remaining weights, and two per gap supply the
real and imaginary parts of its cancellation law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}
open Matrix
namespace Certificate

abbrev J := Option (↥labels ⊕ ↥labels)

theorem size : Fintype.card J = 745 := by
  rw [Fintype.card_option,Fintype.card_sum,FiniteDial.count]

def rhs (p : ℝ) : J → ℝ
  | none => 1 - p
  | some (.inl _) => -p
  | some (.inr _) => 0

def system (r : J → ℝ) : Matrix J J ℝ := Matrix.of fun i j =>
  match i with
  | none => 1
  | some (.inl g) => (rotation (gap 1 g) (r j)).re
  | some (.inr g) => (rotation (gap 1 g) (r j)).im

variable {r w : J → ℝ}

theorem solve (e : system r *ᵥ w = rhs p) :
    ∑ i, w i = 1-p ∧
      ∀ g, ∑ i, (w i:ℂ) * rotation (gap 1 g) (-r i) = -(p:ℂ) := by
  constructor
  · have y := congrFun e none
    simpa only [system,mulVec,dotProduct,of_apply,one_mul,rhs] using y
  intro g
  have x := congrFun e (some (.inl g))
  have y := congrFun e (some (.inr g))
  simp only [system,mulVec,dotProduct,of_apply,rhs] at x y
  have h : ∑ i, (w i:ℂ) * rotation (gap 1 g) (r i) = -(p:ℂ) := by
    apply Complex.ext
    · simpa [Complex.re_sum,Complex.mul_re,mul_comm] using x
    simpa [Complex.im_sum,Complex.mul_im,mul_comm] using y
  have b (i : J) : rotation (gap 1 g) (-r i) = conj (rotation (gap 1 g) (r i)) := by
    rw [flip_time]
    simp only [rotation,mul_neg,neg_mul]
  simpa only [b,map_sum,map_mul,Complex.conj_ofReal,map_neg] using
    congrArg (conj : ℂ → ℂ) h

end Certificate

end ClockNetwork.PhaseCode
