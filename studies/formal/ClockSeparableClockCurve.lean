import Formal.ClockSeparableClockBounds

/-!
A six-real-entry table of probabilities identifies the
full response model, including the absolute probability
scale. Positive frequency is needed for the phase probes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}

def wave (r m : ℝ) (z : Bool → ℂ) (j : Bool) (s : ℝ) :=
  (m + (spin (speed r j*s) * z j).re)/2

def Fits (r : ℝ) (ρ : Mat Joint) (m : ℝ) (z : Bool → ℂ) : Prop :=
  ∀ j s, BinaryStates.probability (detector r j s) ρ = wave r m z j s

def query (r x : ℝ) (j : Bool) := x / speed r j

theorem samples (d : 0 < r) (m : ℝ) (z : Bool → ℂ) (j : Bool) :
    wave r m z j 0 = (m+(z j).re)/2 ∧
    wave r m z j (query r Real.pi j) = (m-(z j).re)/2 ∧
    wave r m z j (query r (-(Real.pi/2)) j) = (m+(z j).im)/2 := by
  simp only [wave,query,mul_zero,mul_div_cancel₀ _ (speed_pos d j).ne',Complex.mul_re,
    (components _).1,(components _).2,Real.sin_zero,Real.cos_zero,Real.cos_pi,Real.sin_pi,
    Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  exact ⟨by ring,by ring,by ring⟩

theorem unique {m m' : ℝ} {z z' : Bool → ℂ} (d : 0 < r)
    (a : Fits r ρ m z) (b : Fits r ρ m' z') : m = m' ∧ z = z' := by
  have all : ∀ j, m = m' ∧ z j = z' j := by
    intro j
    have f := (a j 0).symm.trans (b j 0)
    have g := (a j (query r Real.pi j)).symm.trans (b j _)
    have k := (a j (query r (-(Real.pi/2)) j)).symm.trans (b j _)
    obtain ⟨l,h,w⟩ := samples d m z j
    obtain ⟨l',h',w'⟩ := samples d m' z' j
    rw [l,l'] at f
    rw [h,h'] at g
    rw [w,w'] at k
    exact ⟨by linarith,Complex.ext (by linarith) (by linarith)⟩
  exact ⟨(all false).1,funext fun j => (all j).2⟩

end ClockNetwork.SeparableClock
