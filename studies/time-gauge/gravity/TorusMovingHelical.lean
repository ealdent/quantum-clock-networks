import TorusMovingRead
import TorusMovingHelix
import TorusMovingSignal
import TorusMovingDuration

/-! # A gravitational wave measurement with a signed calibration on a two-sided interval -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open TorusAtlas
open TorusAtlas.Helix (Params lift kick amplitude componentMap signed)
open TorusSpace
variable {p δ : ℝ} {Y : ℝ → Params}

/-- The calibration interval is fixed before choosing the Fock widths. -/
structure Helical (u : Atlas s c) (a p T ε : ℝ) (Y : ℝ → Params) : Prop where
  time : 0 < T
  clock : Helix.Clock u p ε Y
  segment : Segment u a T ε (lift ∘ Y)
  vacuum : LatticeExact.Vacuum c (u.z (lift (Y 0))) (u.W (lift (Y 0)))
  calibrated : ∀ t, |t| ≤ T → p^2/2 < p*(Y t).2.2.2 ∧ |amplitude (Y t)| ≤ 1

theorem helical_exists (w : Window u a) (hδ : 0 < δ) :
    ∃ (p T ε : ℝ) (Y : ℝ → Params), |p| < δ ∧ Helical u a p T ε Y := by
  obtain ⟨p,ε,T,Y,_,hp,hT,h,q,_,hv⟩ := helix_exists w hδ
  have hc := (h.ode 0 h.start).continuousAt
  have h₁ : ContinuousAt (fun t => p * (Y t).2.2.2) 0 :=
    continuousAt_const.mul hc.snd.snd.snd
  have h₂ : ContinuousAt (fun t => |amplitude (Y t)|) 0 :=
    hc.snd.fst.snd.abs
  have h₃ : p^2/2 < p * (Y 0).2.2.2 := by
    rw [h.initial]
    change p^2/2 < p*p
    nlinarith only [sq_pos_of_ne_zero h.kick_ne]
  have h₄ : |amplitude (Y 0)| < 1 := by simp only [h.initial,Helix.amplitude_kick,abs_zero,zero_lt_one]
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp
    ((h₁.eventually (lt_mem_nhds h₃)).and (h₂.eventually (gt_mem_nhds h₄)))
  have hR := lt_min hT (half_pos hr)
  refine ⟨p,min T (r/2),ε,Y,hp,hR,h,q.restrict hR.le (min_le_left _ _),hv,?_⟩
  intro t ht
  have he := hu (a:=t) (Metric.mem_ball.mpr (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hr)))
  exact ⟨he.1,le_of_lt he.2⟩

namespace Helical
variable (h : Helical u a p T ε Y)
include h

theorem interval : Icc (-T) T ⊆ Ioo (-ε) ε := fun _ ht => h.segment.in_time (abs_le.mpr ht)

theorem speed : ∃ V, Speed u T (lift ∘ Y) V := helix_speed h.clock h.segment

theorem amplitude_read (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T) :
    (signal β ρ h.clock.kick_ne).value (label β ρ (lift ∘ Y) t) = amplitude (Y t) :=
  Signal.calibrated β ρ (h.calibrated _ ht).1 (h.calibrated _ ht).2

theorem reads (hb : LocalBounds u a K C) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Reads hb.window β ρ T (lift ∘ Y) (signal β ρ h.clock.kick_ne) (amplitude ∘ Y) := by
  obtain ⟨_,hv⟩ := h.speed
  refine (h.segment.corresponds hb hv).reads h.time.le
    (signal_continuous β ρ h.clock.kick_ne) (signal_cap β ρ h.clock.kick_ne).le
    (fun _ => h.amplitude_read β ρ) ?_ (h.clock.amp.mono h.interval)
  exact componentMap.continuous.comp_continuousOn (h.clock.smooth.continuousOn.mono h.interval)

end Helical

#print axioms helical_exists
#print axioms Helical.interval
#print axioms Helical.speed
#print axioms Helical.amplitude_read
#print axioms Helical.reads

end ADM.Quantum.Motion.Moving
