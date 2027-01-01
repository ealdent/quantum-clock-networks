import SliceKickCompare
import SliceKickLocalized
import SliceTravel
import TorusOrbitEnergyPropagation

/-! # Comparing two fixed preparations under the same nonlinear vacuum dynamics -/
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


abbrev future (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h t : ℝ) : End :=
  view (path β ρ w h) h (meter a ρ j h) t

theorem future_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h t : ℝ) : ‖future β ρ w j h t‖ ≤ 1 := by
  rw [future,view_norm]
  exact contraction _ _ _ _

private theorem moment_error {B : End} {x : ↥neutral} (hx : ‖x‖ = 1) (r : ℝ) :
    |expect B x - r| ≤ ‖B x - (r:ℂ) • x‖ := by
  have he : expect B x - r = (⟪x,B x - (r:ℂ) • x⟫_ℂ).re := by
    rw [expect,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
    simp
  rw [he]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans_eq (by rw [hx,one_mul]))

private theorem detector_zero (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) :
    (detector a ρ j).value 0 = 0 := by
  change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ) 0) = 0
  rw [map_zero,TorusAtlas.Clip.single_zero]

theorem vacuum_limit (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (ht : 0 ≤ T) (ha : T ≤ a) :
    UniformZero (𝓝[>] 0) T (fun h t => expect (future β ρ w j h t) vacuum) := by
  obtain ⟨_,_,e⟩ := Osgood.vacuum_propagation β ρ w ht ha
  have hs := (e _ vacuum_localized).2.2.2.1 (detector a ρ j) (Motion.Readout.continuous _ _ _)
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,hs δ hδ] with h hh he t ht
  have hm := moment_error (B:=future β ρ w j h t) vacuum_unit 0
  rw [sub_zero,future,view_error,U_eq_packet β ρ w hh (fun _ => vacuum) t] at hm
  specialize he t ht
  rw [detector_zero] at he
  exact hm.trans_lt (lt_of_abs_lt he)

theorem launch_limit (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      expect (future β ρ w j h t) (packet ρ j h p) - pointer u a γ j t) := by
  have hs := Motion.Readout.strong q.segment w hb (localized q β ρ) j
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,hs δ hδ] with h hh he t ht
  have hm := moment_error (B:=future β ρ w j h t) (packet_norm ρ j h p) (pointer u a γ j t)
  rw [future,view_error,U_eq_packet β ρ w hh (fun h => packet ρ j h p) t] at hm
  exact hm.trans_lt (lt_of_abs_lt (he t ht))

/-- Both arms are chosen at launch. They carry no information about query time. -/
theorem tracks (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      difference ρ j h p (future β ρ w j h t) - pointer u a γ j t) := by
  intro δ hδ
  filter_upwards [vacuum_limit w β ρ j q.duration.le q.segment.interval _ (half_pos hδ),
    launch_limit q w hb β ρ _ (half_pos hδ)] with h hv hp t ht
  rw [difference,sub_right_comm]
  exact (abs_sub _ _).trans_lt
    ((add_lt_add (hp t ht) (hv t ht)).trans_eq (add_halves δ))

theorem error_limit (a : ℝ) (ρ : TorusQuantum.Width) (p : ℝ) :
    Tendsto (fun h : ℝ => error a ρ h p) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousWithinAt
      (x:=0) (s:=Ioi 0)).tendsto
  simpa only [mul_zero,error] using
    ((ht.const_mul (price a ρ)).const_mul 2).const_mul |p|

#print axioms vacuum_limit
#print axioms launch_limit
#print axioms tracks
#print axioms error_limit
end ADM.Slice.Kick
