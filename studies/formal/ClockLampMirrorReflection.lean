import Formal.ClockLampMirrorPhases

/-!
Reflection preserves each individual response, for any
set of real delays, including the full continuum.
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

theorem phase_reflected (i : Fin 5) :
    lampPhase (conj α) (conj β) a (-t) i = conj (lampPhase α β a t i) := by
  have d : mask (conj α) (conj β) (idx2 i) = conj (mask α β (idx2 i)) := by
    unfold mask
    split_ifs <;> simp
  simp only [lampPhase,d,LampLimit.dial,map_mul,flip_time]
  simp [rotation]

theorem reflection : response (conj α) (conj β) a (-t) = response α β a t := by
  have m : center LampLimit.mass (lampPhase (conj α) (conj β) a (-t)) =
      conj (center LampLimit.mass (lampPhase α β a t)) := by
    simp only [LampReturn.center,phase_reflected,map_sum,map_mul,Complex.conj_ofReal]
  rw [LampReturn.combine,LampReturn.combine,m,Complex.normSq_conj]

theorem even : response 1 1 a (-t) = response 1 1 a t := by
  simpa using (reflection (α:=1) (β:=1) (a:=a) (t:=t))

theorem calibrate (C : Calibrated α β a) : Calibrated (conj α) (conj β) a := by
  refine ⟨mirrored C.toSetting,C.coupling,C.light,?_⟩
  simpa using ((reflection (α:=α) (β:=β) (a:=a) (t:=0)).trans C.dark)

theorem both (s : ℝ) :
    response 1 1 a (-t + if !f then s else -s) = response 1 1 a (t + if f then s else -s) ∧
    response (conj α) (conj β) a (-t + if !f then s else -s) =
      response α β a (t + if f then s else -s) := by
  rw [show (-t + if !f then s else -s) = -(t + if f then s else -s)
        by cases f <;> simp [add_comm]]
  exact ⟨even,reflection⟩

theorem reverse : record (conj α) (conj β) a h (-t) (!f) = record α β a h t f :=
  funext fun i => let b := both (α:=α) (β:=β) (a:=a) (t:=t) (f:=f) (i*h)
                  congrArg₂ (· - ·) b.1 b.2

end ClockNetwork.LampMirror
