import Formal.ClockBandFilterWeights

/-!
A quarter-turn is the signed delay. Undo the phase
of the proposed sign. If the other direction was used,
the residual factor is exactly the alternating sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


def delay := π/2
def tone (f : Bool) (k : ℕ) := spin ((k:ℝ) * signed f delay)
def undo (f : Bool) (k : ℕ) := conj (tone f k)

theorem tone_unit (f : Bool) (k : ℕ) : ‖tone f k‖ = 1 := ToneRead.unit _
theorem undo_unit (f : Bool) (k : ℕ) : ‖undo f k‖ = 1 := by
  rw [undo,Complex.norm_conj,tone_unit]

theorem correct (f : Bool) (k : ℕ) : undo f k * tone f k = 1 := by
  rw [undo,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,tone_unit,one_pow,
    Complex.ofReal_one]

theorem backward (f : Bool) (k : ℕ) : undo f k = tone (!f) k := by
  have h : signed (!f) delay = -signed f delay := by cases f <;> simp [signed]
  rw [undo,tone,tone,h,mul_neg,ToneRead.conj_spin]

theorem half_turn (f : Bool) : spin (signed f delay + signed f delay) = -1 := by
  have b : spin π = -1 := by simp [spin,rotation]
  cases f
  · rw [show signed false delay + signed false delay = -π by
      simp [signed,delay];ring,← ToneRead.conj_spin,b,map_neg,map_one]
  rw [show signed true delay + signed true delay = π by simp [signed,delay],b]

theorem wrong (f : Bool) (k : ℕ) : undo f k * tone (!f) k = (-1:ℂ)^k := by
  rw [backward,tone,← ToneRead.add,← mul_add,← ToneRead.power,half_turn]

theorem relative (k : ℕ) : undo false k = (-1:ℂ)^k * undo true k := by
  rw [← wrong false k,Bool.not_false,mul_assoc,mul_comm (tone true k),correct,mul_one]

end ClockNetwork.BandFilter
