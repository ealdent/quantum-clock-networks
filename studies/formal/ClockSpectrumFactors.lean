import Formal.ClockSpectrumPresence

/-!
Eight integer characteristic polynomials yield six nonlinear factors
and five linear factors. Every exception from a forbidden word is
already present in a legal block.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def p0 (t : ℝ) := t^3-8*t^2+18*t-10
def p1 (t : ℝ) := t^3-8*t^2+16*t-2
def p2 (t : ℝ) := t^5-12*t^4+51*t^3-92*t^2+64*t-11
def p3 (t : ℝ) := t^5-13*t^4+60*t^3-118*t^2+91*t-18
def p4 (t : ℝ) := t^4-11*t^3+38*t^2-44*t+12
def p5 (t : ℝ) := t^3-8*t^2+13*t-4

def Candidate (t : ℝ) := t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨
  p0 t=0 ∨ p1 t=0 ∨ p2 t=0 ∨ p3 t=0 ∨ p4 t=0 ∨ p5 t=0

theorem factor0 (t : ℝ) : characteristic 0 0 0 t = t*(t-2)*p0 t := by
  unfold characteristic secular p0
  ring

theorem factor1 (t : ℝ) : characteristic 0 0 1 t = (t-1)*(t-2)*p1 t := by
  unfold characteristic secular p1
  ring

theorem factor2 (t : ℝ) : characteristic 0 1 0 t = p2 t := by
  unfold characteristic secular p2
  ring

theorem factor3 (t : ℝ) : characteristic 0 1 1 t = p3 t := by
  unfold characteristic secular p3
  ring

theorem factor4 (t : ℝ) : characteristic 1 0 0 t = p2 t := by
  unfold characteristic secular p2
  ring

theorem factor5 (t : ℝ) : characteristic 1 0 1 t = p3 t := by
  unfold characteristic secular p3
  ring

theorem factor6 (t : ℝ) : characteristic 1 1 0 t = (t-3)*p4 t := by
  unfold characteristic secular p4
  ring

theorem factor7 (t : ℝ) : characteristic 1 1 1 t = (t-3)*(t-4)*p5 t := by
  unfold characteristic secular p5
  ring

theorem alternatives (P : Bool → Prop) : (∃ a, P a) ↔ P false ∨ P true := by
  constructor
  · rintro ⟨_|_,e⟩
    · exact Or.inl e
    exact Or.inr e
  exact fun u => u.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem covers (t : ℝ) :
    (∃ a b r : Bool, characteristic (bit a) (bit b) (bit r) t=0) ↔ Candidate t := by
  simp only [alternatives,show bit false = 0 by rfl,show bit true = 1 by rfl,
    factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,
    mul_eq_zero,sub_eq_zero,Candidate]
  tauto

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (h : weight φ=1) (k : weight ψ=1)
include h k

theorem inclusion (t : ℝ) (u : Level (Offset.law A B φ ψ) t) : Candidate t := by
  rcases restriction A B φ ψ h k t u with j|j
  · exact (covers t).mp j
  unfold Candidate
  tauto

theorem exact_levels (hd : 2 ≤ d) (t : ℝ) :
    Level (Offset.law A B φ ψ) t ↔ Candidate t := by
  refine ⟨inclusion A B φ ψ h k t,fun g => ?_⟩
  obtain ⟨a,b,r,q⟩ := (covers t).mpr g
  exact presence A B φ ψ h k hd a b r t q

end ClockNetwork.Spectrum
