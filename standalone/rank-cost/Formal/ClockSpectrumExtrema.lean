import Formal.ClockSpectrumMoments

/-!
Identify the gap and norm from the variational arguments with the
second and last entries of the complete ordered spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

theorem first : levels 0 = 0 := rfl

theorem second_level (p : Offset.Profile) : levels 1 = p.level := by
  change r1.value = p.level
  have h := (roots1.1 _).mp p.equation
  rcases h with j|j|j
  · exact j.symm
  · have m := r17.low
    rw [← j] at m
    norm_num [leftEnd] at m
    linarith [p.below]
  have m := r23.low
  rw [← j] at m
  norm_num [leftEnd] at m
  linarith [p.below]

theorem last_level (p : Offset.Top) : levels 27 = p.level := by
  change r27.value = p.level
  have h := (roots5.1 _).mp p.equation
  rcases h with j|j|j
  · have m := r5.high
    rw [← j] at m
    norm_num [leftEnd] at m
    linarith [p.low]
  · have m := r11.high
    rw [← j] at m
    norm_num [leftEnd] at m
    linarith [p.low]
  exact j.symm

theorem bounds (i : Fin 28) (p : Offset.Profile) (q : Offset.Top) :
    (levels i = 0 ∨ p.level ≤ levels i) ∧ levels i ≤ q.level := by
  rw [← second_level,← last_level]
  refine ⟨?_,ordered.monotone (by omega)⟩
  by_cases e : i=0
  · exact Or.inl (by rw [e,first])
  exact Or.inr (ordered.monotone (by omega))

end ClockNetwork.Spectrum
