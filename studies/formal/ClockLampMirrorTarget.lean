import Formal.ClockLampMirrorReflection
import Formal.ClockDensityDense

/-!
The required transformation to mimic a reversal with an
exchange of the inputs is a single change in the phase of
each band. Good translates occur in every long enough interval.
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

abbrev wave (a t : ℝ) := LampLimit.dial five a t

def Match (α β : ℂ) (a v ε : ℝ) :=
  ∀ i, ‖wave a v i - wave a v 4 * conj (tag α β i)‖ < ε

theorem norm_wave (a t : ℝ) (i : Fin 5) : ‖wave a t i‖ = 1 := mod_one _ _

theorem match_iff (w : 0 < ε) :
    Match α β a t ε ↔
    ∀ i : Fin 4, ‖rotation (four a i) t - conj (tag α β i.castSucc)‖ < ε := by
  have e (i : Fin 4) :
      ‖wave a t i.castSucc - wave a t 4 * conj (tag α β i.castSucc)‖ =
      ‖rotation (four a i) t - conj (tag α β i.castSucc)‖ := by
    rw [← Density.relative a 0]
    simp only [Density.base,zero_add]
    fin_cases i <;> rfl
  exact ⟨fun h i => (e i) ▸ h i.castSucc,fun h i => Fin.lastCases
    (by simpa [tag,mask,idx2,Compressed.row2] using w)
    (fun j => (e j).symm ▸ h j) i⟩

theorem translations (o : Setting α β) (r : a ≠ 0) (w : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T, ∃ v ∈ Set.Icc T (T+L), Match α β a v ε := by
  obtain ⟨L,z,H⟩ := Density.uniform (four_independent r) w
  refine ⟨L,z,fun T => ?_⟩
  have m (i : Fin 4) : ‖conj (tag α β i.castSucc)‖ = 1 := by
    rw [RCLike.norm_conj]
    exact length_one (LampDirection.unit o _)
  obtain ⟨v,k,t⟩ := H _ m T
  exact ⟨v,k,(match_iff w).mpr t⟩

end ClockNetwork.LampMirror
