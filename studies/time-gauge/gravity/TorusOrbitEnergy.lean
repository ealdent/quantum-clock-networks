import TorusOrbitEnergyPropagation

/-! # The center limit in the strong operator topology -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Initialized Localized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- Uniform in time in the strong operator topology on the full physical
Hilbert space, for every bounded continuous residual-invariant symbol. -/
theorem vacuum_strong (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) {B₀ : Detector}
    (hc : Continuous B₀.value) (v : ↥neutral) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      let U := clockU (atPlanck β h) ρ w t
      ‖U.symm ((B₀.dilate (Real.sqrt h)).act (U v)) - (B₀.value 0:ℂ) • v‖) := by
  intro ε hε
  by_cases hv : v = 0
  · exact Eventually.of_forall fun _ _ _ => by simp [hv,hε]
  have hv' := norm_pos_iff.mpr hv
  have hq : ‖(‖v‖:ℂ)⁻¹ • v‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hv'.ne']
  obtain ⟨_,_,q⟩ := vacuum_propagation β ρ w ht ht'
  have hp := (q _ (fixed_localized hq)).2.2.2.1 B₀ hc
  filter_upwards [hp (ε / ‖v‖) (div_pos hε hv')] with h hh t hT
  specialize hh t hT
  unfold packetState at hh
  rw [map_smul,map_smul,smul_comm (B₀.value 0:ℂ),← smul_sub,
    abs_of_nonneg (norm_nonneg _),norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,← div_eq_inv_mul] at hh
  rw [abs_of_nonneg (norm_nonneg _),← (clockU (atPlanck β h) ρ w t).norm_map, map_sub,
    map_smul,LinearIsometryEquiv.apply_symm_apply]
  exact (div_lt_div_iff_of_pos_right hv').mp hh

#print axioms vacuum_strong
end ADM.Quantum.Osgood
