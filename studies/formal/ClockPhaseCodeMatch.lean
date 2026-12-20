import Formal.ClockPhaseCodeColour

/-!
All integer relations of the physical spectrum hold on the code,
including after nonzero rescaling of the real energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate

theorem match_levels : Compatible levels tone := by
  intro z h
  rw [blocks levels z rfl rfl rfl rfl rfl] at h
  obtain ⟨s0,s1,s2,s3,s4,s5,t⟩ := (all_relations (z ∘ idx0) (z ∘ idx1)
    (z ∘ idx2) (z ∘ idx3) (z ∘ idx4) (z ∘ idx5) (ordinary z)).mp h
  have w (i : Fin 28) (k : ℤ) (v : code i = k) : tone i = k := congrArg Int.cast v
  have u : tone 0 = 0 := by norm_num [w 0 0 rfl]
  have v : tone 7 = 1 := by norm_num [w 7 1 rfl]
  have p : tone 12 = 2 := by norm_num [w 12 2 rfl]
  have q : tone 16 = 3 := by norm_num [w 16 3 rfl]
  have r : tone 21 = 4 := by norm_num [w 21 4 rfl]
  obtain ⟨a,b,c,d,e,f⟩ := traces
  rw [blocks tone z u v p q r,const_blend s0 0 a,const_blend s3 0 d,
    const_blend s5 0 f,const_blend s1 0 b,const_blend s2 0 c,const_blend s4 0 e]
  unfold traceSum at t
  rw [← Int.cast_eq_zero (α:=ℝ)] at t
  push_cast at t ⊢
  linear_combination t

theorem scaled {a : ℝ} (h : a ≠ 0) : Compatible (fun i => a * levels i) tone := by
  intro z q
  apply match_levels
  apply mul_left_cancel₀ h
  rw [mul_zero,mul_sum]
  simpa only [mul_left_comm a] using q

end ClockNetwork.PhaseCode
