import SliceKick
import SliceSpeed

/-! # Rest and moving velocity limits, including endpoints of the comparison window -/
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

open Osgood (Barrier Track fullBracket unitFrame shearX fullBracket_joint
  shearProbe_smooth shearDetector_lifts expect_centered)
variable {β : ScaleTT.Frame} {w : Window u a} {L : ℝ}


abbrev rate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h t : ℝ) : End :=
  velocity (path β ρ w h) h (meter a ρ j h) t

theorem vacuum_bracket {D C : ℝ} {F : ℝ → Osgood.Detector}
    (e : Barrier T D C β ρ w F) (tr : Track T F (fun _ => 0)) (hT : 0 < T)
    (j : Fin 5) (ht : |t| ≤ T) :
    fullBracket (unitFrame β) ρ w t (shearProbe_smooth zero_lt_one j (a⁻¹ • shearX ρ))
      0 = 0 := by
  let b := a⁻¹ • shearX ρ
  let H := shearProbe_smooth zero_lt_one j b
  let f (r : ℝ) := fullBracket (unitFrame β) ρ w r H 0
  have hF := (fullBracket_joint (unitFrame β) ρ w H).comp_continuousOn
      ((continuousOn_id (s := Icc (-T) T)).prodMk tr.continuous)
  have hf : ContinuousOn f (Icc (-T) T) := hF
  have hz : EqOn f (fun _ => 0) (Ioo (-T) T) := by
    intro r hr
    have hd := e.hamilton tr vacuum_localized H (shearDetector_lifts zero_lt_one j b)
      (abs_lt.mpr hr)
    exact hd.unique (hasDerivAt_const r _)
  have h : -T ≠ T := ((neg_lt_zero.mpr hT).trans hT).ne
  exact hz.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo h).symm.subset (abs_le.mp ht)

theorem vacuum_rate (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (hT : 0 < T) (ha : T ≤ a) :
    UniformZero (𝓝[>] 0) T (fun h t => ‖rate β ρ w j h t vacuum‖) := by
  obtain ⟨_,_,_,_,_,_,e,tr⟩ := Osgood.vacuum_barrier β ρ w hT.le ha
  let b := a⁻¹ • shearX ρ
  have hs := rate_strong e tr vacuum_localized (shearProbe_smooth zero_lt_one j b)
    (shearDetector_lifts zero_lt_one j b)
  intro η hη
  filter_upwards [hs η hη] with h he t ht
  specialize he t ht
  rw [vacuum_bracket e tr hT j ht,Complex.ofReal_zero,zero_smul,sub_zero] at he
  exact he

/-- Strong contrast-velocity convergence for the same vacuum and the same pulse. -/
theorem commutator_rate (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      let V := pulse a ρ j h p
      let R := rate β ρ w j h t
      ‖(R*V-V*R) vacuum - Complex.ofReal (deriv (pointer u a γ j) t) • V vacuum‖) := by
  intro η hη
  filter_upwards [vacuum_rate w β ρ j q.duration q.segment.interval _ (half_pos hη),
    meter_velocity_limit q w hb (pulse_localized q w.pos β ρ) _ (half_pos hη)]
    with h hv hp t ht
  dsimp only
  rw [abs_of_nonneg (norm_nonneg _),ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,sub_right_comm]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [pulse_norm]
  exact (add_lt_add (lt_of_abs_lt (hp t ht)) (lt_of_abs_lt (hv t ht))).trans_eq (add_halves η)

#print axioms vacuum_bracket
#print axioms vacuum_rate
#print axioms commutator_rate
end ADM.Slice.Kick
