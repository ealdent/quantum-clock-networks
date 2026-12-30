import TorusMovingHelical

/-! # Signed one-shot quantum time and intrinsic curvature on an exact Einstein wave -/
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

open Osgood.Pair

namespace Helical
variable (h : Helical u a p T ε Y)
include h

theorem proper (b : Gauge u) (hb : LocalBounds u a K C)
    (hp : Localized (label β ρ (lift ∘ Y) 0) ψ) {η : ℝ} (hy : 0 < η) :
    UniformZero (𝓝[>] 0) T (fun hbar t =>
      OneShot.failure T (amplitude ∘ Y) (duration b Y)
        (observable (signal β ρ h.clock.kick_ne) hbar) (Sample.resolution hbar)
        (packetState β ρ hb.window ψ hbar t) t η) :=
  (h.reads hb β ρ).2 ψ hp (duration b Y)
    ((duration_continuous h.clock b).mono h.interval) η hy

theorem intrinsic (x : Point) (hb : LocalBounds u a K C)
    (hp : Localized (label β ρ (lift ∘ Y) 0) ψ) {η : ℝ} (hy : 0 < η) :
    UniformZero (𝓝[>] 0) T (fun hbar t =>
      OneShot.failure T (amplitude ∘ Y) (fun r => -eval x (g (u.z (lift (Y r)))).ric)
        (observable (signal β ρ h.clock.kick_ne) hbar) (Sample.resolution hbar)
        (packetState β ρ hb.window ψ hbar t) t η) := by
  refine (h.reads hb β ρ).2 ψ hp _ ?_ η hy
  have hs : ContinuousOn (fun r => signed (Y r)^2) (Icc (-T) T) := by
    intro t ht
    have ht' := h.interval ht
    exact (((Helix.signed_smooth (h.clock.prepared t ht').ball).continuousAt.comp
      (h.clock.ode t ht').continuousAt).pow 2).continuousWithinAt
  exact hs.congr fun r hr => Helix.curvature_exact (h.clock.prepared r (h.interval hr)).ball x

end Helical

/-- Exact local Einstein evolution, launch and quantum readout on one
and the same path. The fixed nonzero kick sets the calibration. -/
theorem helical_clock (u : Atlas s c) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ (K C : ℝ) (hb : LocalBounds u a K C)
      (p T ε : ℝ) (Y : ℝ → Params) (h : Helical u a p T ε Y),
      |p| < δ ∧
      (∀ (b : Gauge u) (t : ℝ), |t| ≤ T → ∀ (x : Point) (v w : Homogeneous.Tangent),
        Spacetime.Geometry.ricci b (lift ∘ Y) t x v w =
          3*c^2/16 * Homogeneous.line b (lift (Y t)) x v w) ∧
      (∀ t ∈ Ioc 0 T, (∃ i : TensorForm.Index,
        LatticeAtlas.coefficient (lift (Y t)).2.1.2 i ≠ 0) ∧
        ∀ x : Point, eval x (g (u.z (lift (Y t)))).ric < 0) ∧
      (∀ b : Gauge u, StrictMonoOn (duration b Y) (Icc (-T) T) ∧
        deriv (duration b Y) 0 = 4 / sqrt (c^2 + (16/3)*exp (-(6*s))*p^2) ∧
        deriv (duration b Y) 0 < 4 / |c|) ∧
      Corresponds hb.window T ε (lift ∘ Y) ∧
      ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
        (∃ ψ, Initialized (label β ρ (lift ∘ Y) 0) ψ) ∧
        Reads hb.window β ρ T (lift ∘ Y) (signal β ρ h.clock.kick_ne) (amplitude ∘ Y) := by
  obtain ⟨K,C,hb⟩ := local_bounds u
  filter_upwards [hb] with a ha
  obtain ⟨p,T,ε,Y,hp,h⟩ := helical_exists ha.window hδ
  obtain ⟨V,hv⟩ := h.speed
  refine ⟨K,C,ha,p,T,ε,Y,h,hp,
    fun b t ht => h.clock.spacetime b (h.segment.in_time ht),?_,
    fun b => ⟨(duration_strict h.clock b).mono h.interval,duration_launch h.clock b⟩,
    h.segment.corresponds ha hv,?_⟩
  · intro t ht
    have hc : t ∈ Ioo 0 ε := ⟨ht.1,ht.2.trans_lt h.segment.margin⟩
    exact ⟨h.clock.wave hc,h.clock.negative hc⟩
  intro β ρ
  obtain ⟨ψ,hi,_⟩ := h.segment.prepared ha.window ha.one ha.control
    (h.segment.transport ha hv) h.vacuum β ρ
  exact ⟨⟨ψ,hi⟩,h.reads ha β ρ⟩

#print axioms Helical.proper
#print axioms Helical.intrinsic
#print axioms helical_clock

end ADM.Quantum.Motion.Moving
