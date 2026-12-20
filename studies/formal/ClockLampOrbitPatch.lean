import Formal.ClockLampFrameFive

/-!
Relative angles in the five occupied bands obey every
integer energy relation after removing their common mean.
This step uses the exact arithmetic of the full spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate

def patch (x : Fin 5 → ℝ) (i : Fin 28) :=
  ∑ k, if idx2 k = i then x k else 0

theorem at_band (x : Fin 5 → ℝ) (j : Fin 5) : patch x (idx2 j) = x j := by
  simp [patch,LampLimit.injective.eq_iff]

theorem outside (x : Fin 5 → ℝ) (i : Fin 28) (e : i ∉ Set.range idx2) : patch x i = 0 := by
  exact sum_eq_zero fun k _ => if_neg (fun h => e ⟨k,h⟩)

theorem uniform {z : Fin 28 → ℤ} (h : ∑ i, (z i:ℝ) * levels i = 0) :
    Arithmetic.Constant (z ∘ idx2) := by
  rw [blocks levels z rfl rfl rfl rfl rfl] at h
  exact ((all_relations (z ∘ idx0) (z ∘ idx1) (z ∘ idx2)
    (z ∘ idx3) (z ∘ idx4) (z ∘ idx5) (ordinary z)).mp h).2.2.1

theorem allowed (x : Fin 5 → ℝ) (m : ∑ j, x j = 0) : Compatible levels (patch x) := by
  intro z h
  have t (i : Fin 5) : z (idx2 i) = z (idx2 0) := uniform h i 0
  simp only [patch,mul_sum]
  rw [sum_comm]
  simp [mul_ite,t,← mul_sum,m]

end ClockNetwork.LampOrbit
