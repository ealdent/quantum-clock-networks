import SliceKickPulse
import TorusCappedPacketState

/-! # One fixed vacuum probe, and a pulse invisible to every exactly commuting operator -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (pointer speed speed_pos)
open AntiWick.Infinite (vacuum_unit)
open AntiWick.Infinite.Packet (vacuum_localized)
open Sharp.Free (path U_eq_packet)
open Osgood (expect UniformZero)
variable {s c T ε δ t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}


open AntiWick.Infinite.Packet (Localized)

/-- An exactly commuting effect sees no change whatsoever, even at finite h.
This requires no bound on the norm of B beyond bounded linearity. -/
theorem invisible (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5) (hh : 0 < h)
    (p : ℝ) {B : End} (hc : Commute (meter a ρ j h) B) (x : ↥neutral) :
    let V := pulse a ρ j h p
    ⟪V x,B (V x)⟫_ℂ = ⟪x,B x⟫_ℂ := by
  have he := pulse_bound ha ρ j hh p B x
  dsimp only at he ⊢
  rw [hc.eq,sub_self,@norm_zero End _,mul_zero,zero_mul] at he
  have hz := norm_le_zero_iff.mp he
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,sub_eq_zero] at hz
  rw [hz,pulse_inner]

theorem pulse_localized (q : Launch u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => pulse a ρ j h p vacuum) := by
  refine AntiWick.Infinite.Packet.Capped.localized_of_close (localized q β ρ)
    (fun _ _ => (pulse_norm _ _ _ _ _ _).trans vacuum_unit) ?_
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (error_limit a ρ p)
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [norm_sub_rev]
  have hv := pulse_close ha ρ j hh p
  have hv0 := le_trans (norm_nonneg _) hv
  unfold error
  linarith only [hv,hv0]

theorem vacuum_strong (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (ht : 0 ≤ T) (ha : T ≤ a) :
    UniformZero (𝓝[>] 0) T (fun h t => ‖future β ρ w j h t vacuum‖) := by
  obtain ⟨_,_,e⟩ := Osgood.vacuum_propagation β ρ w ht ha
  have hs := (e _ vacuum_localized).2.2.2.1 (detector a ρ j) (Motion.Readout.continuous _ _ _)
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,hs δ hδ] with h hh he t hit
  specialize he t hit
  have hz : (detector a ρ j).value 0 = 0 := by
    change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ) 0) = 0
    rw [map_zero,TorusAtlas.Clip.single_zero]
  rw [hz,Complex.ofReal_zero,zero_smul,sub_zero] at he
  have hq := view_error (path β ρ w h) h (meter a ρ j h) 0 vacuum t
  rw [zero_smul,sub_zero,zero_smul,sub_zero,U_eq_packet β ρ w hh (fun _ => vacuum) t] at hq
  rwa [future,hq]

theorem pulse_strong (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      let x := pulse a ρ j h p vacuum
      ‖future β ρ w j h t x - (pointer u a γ j t : ℂ) • x‖) := by
  have hs := Motion.Readout.strong q.segment w hb (pulse_localized q w.pos β ρ) j
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,hs δ hδ] with h hh he t ht
  dsimp only
  rw [future,view_error,U_eq_packet β ρ w hh (fun h => pulse a ρ j h p vacuum) t]
  exact he t ht

/-- Strong, order-one unequal-time commutator on the vacuum alone. The probe
is a unitary function of the initial bounded meter, at pulse rate a/h. -/
theorem vacuum_commutator (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      let V := pulse a ρ j h p
      let B := future β ρ w j h t
      ‖(B*V-V*B) vacuum - (pointer u a γ j t : ℂ) • V vacuum‖) := by
  intro η hη
  filter_upwards [vacuum_strong w β ρ j q.duration.le q.segment.interval _ (half_pos hη),
    pulse_strong q w hb β ρ _ (half_pos hη)] with h hv hp t ht
  dsimp only
  rw [abs_of_nonneg (norm_nonneg _),ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,sub_right_comm]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [pulse_norm]
  exact (add_lt_add (lt_of_abs_lt (hp t ht)) (lt_of_abs_lt (hv t ht))).trans_eq (add_halves η)

#print axioms invisible
#print axioms pulse_localized
#print axioms vacuum_strong
#print axioms pulse_strong
#print axioms vacuum_commutator
end ADM.Slice.Kick
