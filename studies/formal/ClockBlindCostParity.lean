import Formal.ClockBlindCostSquares

/-!
Reversing the clock flips only the diagonal odd coordinate. Population reflection flips only the cross coordinate. Taking both differences keeps just the odd-odd monomials.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}

def project (F : ℝ → ℝ → ℂ) := antisym (fun p t => (F p t).re)

theorem signs (p t : ℝ) :
    oddPart p (-t) = -oddPart p t ∧ cross p (-t) = cross p t ∧
    oddPart (1-p) t = oddPart p t ∧ cross (1-p) t = -cross p t ∧
    PortRead.gain (-t) = PortRead.gain t := by
  have a : amplitude (1-p) = amplitude p := by
    rw [PortPoly.amplitude,PortPoly.amplitude,show 1-(1-p)=p by ring,mul_comm]
  simp only [oddPart,cross,a,Real.sin_neg,PortRead.gain,Real.cos_neg,mul_neg]
  exact ⟨trivial,trivial,trivial,by ring,trivial⟩

theorem reflect (h : Terms n f) (p u : ℝ) : f (1-p) u = f p u := by
  induction h with
  | one c l v b =>
    simp only [LagMoment.term,show PortPoly.overlap (1-p) = PortPoly.overlap p by
      unfold PortPoly.overlap;ring]
  | add _ _ a b => exact congrArg₂ (·+·) a b

theorem odd_odd (c : ℂ) (i j : ℕ) (h : Terms m f) (p t : ℝ) :
    project (basis c i j f) p t =
      c.re * (oddPart p t ^ i - (-oddPart p t) ^ i) *
        (cross p t ^ j - (-cross p t) ^ j) * f p (PortRead.gain t) := by
  obtain ⟨a,b,y,z,o⟩ := signs p t
  have r := signs (1-p) t
  simp only [project,antisym,basis,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,a,b,r.1,r.2.1,y,z,o,reflect h p]
  ring

theorem power (h : Terms n f) (k : ℕ) :
    Terms (n*k) (fun p u => f p u ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using LagMoment.constant 1 (n*0)
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

end ClockNetwork.BlindCost
