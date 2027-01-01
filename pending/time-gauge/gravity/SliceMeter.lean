import SliceMeterCalibration

/-! # A moving Einstein clock outside the local geometric class -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology InnerProductSpace
open Pair (Block Op)
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Initialized Localized)
open Quantum.Osgood (packetState expect)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open Quantum.TorusAtlas.Homogeneous.Einstein (ric components dual tidal)
open TorusSpace (Point)

/-- One rate L, one packet family, all pairs of times and all candidate
detectors. The first bound needs no smallness condition on h. The second
clause uses one small-h threshold for both the exact and approximate tests. -/
structure MeterLimits (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (γ : ℝ → TorusAtlas.State) (j : Fin 5) (T L : ℝ)
    (ψ : ℝ → ↥neutral) : Prop where
  calibration : ∀ h : ℝ, 0 < h → ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → ∀ Z : Op ↥neutral,
    IsSelfAdjoint Z → Geometric (path β ρ w h) h Z r t →
    let x := packetState β ρ w ψ h
    let P := pointer u a γ j
    L * |t-r| ≤ max (meterError Z (x t) (P t)) (meterError Z (x r) (P r))
  joint : ∀ᶠ h : ℝ in 𝓝[>] 0,
    (∀ (G : Pair.Field ↥neutral) (g : ℝ → X → Block ↥neutral),
      {t | |t| ≤ T ∧ Fits G g t (view (path β ρ w h) h (meter a ρ j h) t)}.Countable) ∧
    ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → ∀ Z : Op ↥neutral,
      IsSelfAdjoint Z → Geometric (path β ρ w h) h Z r t →
      let Y := meter a ρ j h
      let x := packetState β ρ w ψ h
      L * |t-r| / 2 ≤ max ‖(Z-Y) (x t)‖ ‖(Z-Y) (x r)‖ ∧
        max ‖(Z-Y) (x t)‖ ‖(Z-Y) (x r)‖ ≤ ‖Z-Y‖

theorem meter_limits (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (hp : Localized (label β ρ γ 0) ψ) :
    MeterLimits β ρ w γ j T (speed u a j p / 2) ψ := by
  refine ⟨?_,(meter_countable q w hb β ρ).and
    (meter_packet_gap q w hb hp (half_lt_self (speed_pos w.pos q.clock)))⟩
  intro h hh r t hr ht Z hz hg
  dsimp only
  rw [div_mul_eq_mul_div]
  exact calibration_gap q w hh (hp.unit h hh) hr ht hz hg

/-- Actual vacuum launches with nonzero tidal curvature, propagated
normalized packets and a common positive obstruction coefficient.
The preparation and small-h threshold may depend on the widths. -/
theorem einstein_meter (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧ Nonempty (Gauge u) ∧
      ∀ j : Fin 5, ∀ d : ℝ, 0 < d →
        ∃ (p T ε : ℝ) (γ : ℝ → TorusAtlas.State),
          |p| < d ∧ p ≠ 0 ∧ 0 < T ∧ Launch u a j p T ε γ ∧
          (∀ b : Gauge u, ∀ t : ℝ, |t| ≤ T → ∀ x : Point,
            (∀ i k, ric (components b γ) (dual b γ) i k (t,x) =
              (3*c^2/16) * components b γ i k (t,x)) ∧
            ∃ i j k l, tidal b γ (t,x) i j k l ≠ 0) ∧
          ∃ L > 0, ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
            (∀ h, IsSelfAdjoint (meter a ρ j h) ∧ ‖meter a ρ j h‖ ≤ 1) ∧
            ∃ ψ, Initialized (label β ρ γ 0) ψ ∧
              (∃ F, Osgood.Propagates T β ρ w F (label β ρ γ) ψ) ∧
              MeterLimits β ρ w γ j T L ψ := by
  obtain ⟨u,a,w,hb,hg,hq⟩ := einstein_travel s hc
  refine ⟨u,a,w,hb,hg,?_⟩
  intro j d hd
  obtain ⟨p,T,ε,γ,hp,hn,ht,q,_,he,_,_,_,_,h⟩ := hq j d hd
  refine ⟨p,T,ε,γ,hp,hn,ht,q,he,_,half_pos (speed_pos w.pos q.clock),?_⟩
  intro β ρ
  obtain ⟨hm,⟨ψ,hi,hf⟩,_⟩ := h β ρ
  exact ⟨hm,ψ,hi,hf,meter_limits q w hb hi.localized⟩

#print axioms meter_limits
#print axioms einstein_meter

end ADM.Slice
