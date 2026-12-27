import Formal.ClockLampMirrorIntensities

/-!
One translate exchanges both preparations at once, to
uniform accuracy for the entire real line of settings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open LampDirection
variable {μ ν : ℂ} {u ε : ℝ} {f g : Bool}

variable {v : ℝ}

theorem translate_wave (i : Fin 5) :
    wave a (v-t) i = wave a v i * conj (wave a t i) := by
  simp only [wave,LampLimit.dial,sub_eq_add_neg,Onset.shift,flip_time]
  simp [rotation]

theorem first (g : Match α β a v ε) (t : ℝ) (i : Fin 5) :
    ‖lampPhase 1 1 a (v-t) i - wave a v 4 * conj (lampPhase α β a t i)‖ < ε := by
  have j : lampPhase 1 1 a (v-t) i = wave a (v-t) i := by simp [lampPhase,mask,wave]
  rw [j,translate_wave]
  change ‖_ - wave a v 4 * conj (tag α β i * wave a t i)‖ < _
  rw [map_mul,← mul_assoc,← sub_mul,norm_mul,RCLike.norm_conj,norm_wave,mul_one]
  exact g i

theorem second (o : Setting α β) (g : Match α β a v ε) (t : ℝ) (i : Fin 5) :
    ‖lampPhase α β a (v-t) i - wave a v 4 * conj (lampPhase 1 1 a t i)‖ < ε := by
  let d := tag α β i
  have b : d * conj d = 1 := unit_pair (LampDirection.unit o i)
  have j : lampPhase 1 1 a t i = wave a t i := by simp [lampPhase,mask,wave]
  rw [j]
  change ‖d * wave a (v-t) i - _‖ < _
  rw [translate_wave]
  have e : d * (wave a v i * conj (wave a t i)) - wave a v 4 * conj (wave a t i) =
      d * (wave a v i - wave a v 4 * conj d) * conj (wave a t i) := by
    linear_combination wave a v 4 * conj (wave a t i) * b
  have m : ‖d‖ = 1 := length_one (LampDirection.unit o i)
  rw [e,norm_mul,norm_mul,m,one_mul,RCLike.norm_conj,norm_wave,mul_one]
  exact g i

theorem exchange (C : Calibrated α β a) (g : Match α β a v ε) (t : ℝ) :
    |response 1 1 a (v-t) - response α β a t| ≤ 2*ε ∧
    |response α β a (v-t) - response 1 1 a t| ≤ 2*ε := by
  simp only [LampReturn.combine]
  exact ⟨perturb C.mass (norm_phase (map_one _) (map_one _)) (norm_phase C.first C.second)
      (norm_wave a v 4) (first g t),
    perturb C.mass (norm_phase C.first C.second) (norm_phase (map_one _) (map_one _))
      (norm_wave a v 4) (second C.toSetting g t)⟩

end ClockNetwork.LampMirror
