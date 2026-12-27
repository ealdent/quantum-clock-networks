import Formal.ClockLampReturnVariance

/-!
The five weights are strictly positive. Their sum is forced
by the perfect response of the starting word. The two altered
phase factors leave the last three coordinates unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Arithmetic
variable {α β : ℂ}

theorem positive (i : Fin 5) : 0 < LampLimit.mass i := by
  fin_cases i
  · exact LampLimit.short.1
  · exact LampLimit.short.2.2.1
  · exact tail_pos.1
  · exact tail_pos.2.1
  exact tail_pos.2.2

def lampPhase (α β : ℂ) (a t : ℝ) (i : Fin 5) :=
  mask α β (idx2 i) * LampLimit.dial five a t i

def response (α β : ℂ) (a t : ℝ) :=
  Complex.normSq (pulse (amplitudes α β) (LampLimit.dial five a t))

theorem combine : response α β a t =
    Complex.normSq (center LampLimit.mass (lampPhase α β a t)) := by
  unfold response pulse center lampPhase amplitudes
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem modulus (x : Complex.normSq α = 1) (y : Complex.normSq β = 1)
    (i : Fin 5) : Complex.normSq (lampPhase α β a t i) = 1 := by
  rw [lampPhase,Complex.normSq_mul,LampLimit.dial,Complex.normSq_eq_norm_sq (rotation _ _),
    mod_one,one_pow,mul_one]
  unfold mask
  split <;> [exact x; split <;> [exact y; simp]]

theorem total (e : response 1 1 a 0 = 1) : ∑ i, LampLimit.mass i = 1 := by
  rw [combine] at e
  have d : center LampLimit.mass (lampPhase 1 1 a 0) = ((∑ i, LampLimit.mass i:ℝ):ℂ) := by
    simp [center,lampPhase,mask,LampLimit.dial,rotation]
  rw [d,Complex.normSq_ofReal] at e
  have p := sum_nonneg (s:=univ) (fun i _ => (positive i).le)
  nlinarith

end ClockNetwork.LampReturn
