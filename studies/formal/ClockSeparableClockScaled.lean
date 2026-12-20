import Formal.ClockSeparableClockRegion

/-!
Unconditional probabilities equal to a constant times the
two ideal curves can be produced by a separable source
precisely on the closed interval from zero to one quarter.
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
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}
variable {modes : I → Bool → ℂ} {levels : I → ℝ}

def harmonic (r β t : ℝ) (j : Bool) := spin (DualTone.phase r β j t)
def Rescaled (r β t c : ℝ) (ρ : Mat Joint) : Prop :=
  ∀ j s, BinaryStates.probability (detector r j s) ρ = c * DualTone.pair r β j (t+s)

theorem wave_scale (r β t c : ℝ) (j : Bool) (s : ℝ) :
    wave r c (fun i => (c:ℂ) * harmonic r β t i) j s =
      c * DualTone.pair r β j (t+s) := by
  have h : speed r j*s + DualTone.phase r β j t = DualTone.phase r β j (t+s) := by
    unfold DualTone.phase
    ring
  rw [wave,harmonic,mul_left_comm _ (c:ℂ),Complex.re_ofReal_mul,← ToneRead.add,h,
    (components _).1,DualTone.pair,DualTone.chance]
  ring

theorem rescaled (r β t c : ℝ) (ρ : Mat Joint) :
    Rescaled r β t c ρ ↔ Fits r ρ c (fun j => (c:ℂ) * harmonic r β t j) := by
  simp only [Rescaled,Fits,wave_scale]

theorem criterion (r β t c : ℝ) :
    Region c (fun j => (c:ℂ) * harmonic r β t j) ↔ c ∈ Set.Icc 0 (1/4:ℝ) := by
  simp only [Region,norm_mul,Complex.norm_real,Real.norm_eq_abs,harmonic,unit,mul_one]
  constructor
  · rintro ⟨b,d,_⟩
    exact ⟨(abs_nonneg c).trans (b false),by linarith [le_abs_self c]⟩
  rintro ⟨d,e⟩
  rw [abs_of_nonneg d]
  exact ⟨fun _ => le_rfl,by linarith,by linarith⟩

theorem quarter (d : 0 < r) (β t c : ℝ) :
    ((∃ ρ, Separable ρ ∧ Rescaled r β t c ρ) ↔ c ∈ Set.Icc 0 (1/4:ℝ)) ∧
    ((∃ ρ, Physical r ρ ∧ Separable ρ ∧ Rescaled r β t c ρ) ↔ c ∈ Set.Icc 0 (1/4:ℝ)) := by
  simp only [rescaled,← criterion r β t c]
  exact classification d _ _

end ClockNetwork.SeparableClock
