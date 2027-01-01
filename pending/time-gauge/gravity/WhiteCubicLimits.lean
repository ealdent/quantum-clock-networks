import WhiteCubicProjection

/-! # The pointwise cutoff limit cannot be interpreted as a weak Hilbert limit -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open Oscillator.Approx

/-- In particular the cubic functional itself does not belong to the
original polynomial core as a function on smooth fields. -/
theorem no_core {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0) {F : R → ℂ}
    (hF : ∀ u, F u = c * (avg (a*u^3) : ℂ)) : F ∉ polys := by
  intro hp
  let p : P := ⟨F,hp⟩
  refine no_vector ha (mul_ne_zero (by norm_num : (6:ℂ) ≠ 0) hc)
    ⟨embed p,fun f g h => coefficient_of_third ?_⟩
  intro x
  change third F f g h x = _
  rw [funext hF]
  exact third_cubic a f g h c x

/-- Test only the third sector. A weak Hilbert limit is impossible, even
for a net where norm divergence on its own would be insufficient. -/
theorem projected_no_weak {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (u : Finset R → Space) (hu : ∀ s, Invisible (u s)) :
    ¬∃ ψ : Space, ∀ p : P, Tendsto
      (fun s => ⟪embed p,embed (projected (Projection.onto s) a c) - u s⟫_ℂ)
      atTop (𝓝 ⟪embed p,ψ⟫_ℂ) := by
  rintro ⟨ψ,hψ⟩
  refine no_vector ha (mul_ne_zero (by norm_num : (6:ℂ) ≠ 0) hc)
    ⟨ψ,fun f g h => tendsto_nhds_unique (hψ (wick f g h)) ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_fixes f,eventually_fixes g,eventually_fixes h] with s hf hg hh
  rw [inner_sub_right]
  change _ = coefficient (embed (projected (Projection.onto s) a c)) f g h -
    coefficient (u s) f g h
  rw [projected_coefficient,hu s,sub_zero,hf,hg,hh,localForm]

#print axioms no_core
#print axioms projected_no_weak
end ADM.Quantum.HalfFock.WhiteCubic
