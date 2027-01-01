import SliceTravelMeter

/-! # Actual vacuum examples with a moving bounded quantum shear -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (reading reading_exact signal)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (detector meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral physical_norm)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.Osgood (packetState clockK atPlanck)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε δ p r t h : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- A velocity witness on the specified time segment for the chosen generator. -/
def VelocityWitness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : TorusUnitary.Path E) (h : ℝ) (Y : E →L[ℂ] E) (r t κ : ℝ) :=
  ∃ v ∈ uIcc r t, κ*h ≤ ‖view A h Y v * velocity A h Y v -
    velocity A h Y v * view A h Y v‖

private theorem witness_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : TorusUnitary.Path E) {h C L : ℝ} {Y : E →L[ℂ] E}
    (hh : 0 < h) (hY : IsSelfAdjoint Y) (hC : 0 < C) (hc : ∀ z, ‖A.H z‖ ≤ C)
    (hL : 0 ≤ L) (ht : 0 < |t-r|) (hm : L * |t-r| ≤ ‖view A h Y t - view A h Y r‖) :
    VelocityWitness A h Y r t (L^2 / (2*C)) :=
  travel_witness A hh hY hC hc hL ht hm

/-- A single time-independent meter per h. The speed witness can depend on h. -/
def Travels (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (T Δ κ : ℝ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0,
    let A := path β ρ w h
    let Y := meter a ρ j h
    Δ ≤ ‖view A h Y T - Y‖ ∧ VelocityWitness A h Y 0 T κ

/-- The constants are independent of the frame and width. The threshold
for how small h must be may depend on both. -/
theorem travel_exact (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Travels β ρ w j T (speed u a j p / 2 * T) ((speed u a j p / 2)^2 / (2 * pathPrice w)) := by
  have ht := q.duration
  have hu := travel_separated q w hb β ρ ht
  filter_upwards [self_mem_nhdsWithin,hu] with h hh he
  have hm := (he 0 T (by simpa only [abs_zero] using ht.le)
    (abs_of_pos ht).le (by rw [sub_zero,abs_of_pos ht])).1
  dsimp only
  refine ⟨?_,witness_gap (path β ρ w h) hh (Motion.Readout.hermitian a ρ j h)
    (pathPrice_pos w) (path_bound β ρ w h) (half_pos (speed_pos w.pos q.clock)).le
    (by rw [sub_zero,abs_of_pos ht]; exact ht) hm⟩
  rw [sub_zero,abs_of_pos ht,view_zero] at hm
  exact hm

theorem travel (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ Δ > 0, ∃ κ > 0, Travels β ρ w j T Δ κ := by
  have hs := half_pos (speed_pos w.pos q.clock)
  exact ⟨_,mul_pos hs q.duration,_,div_pos (pow_pos hs 2)
    (mul_pos (by norm_num : (0:ℝ) < 2) (pathPrice_pos w)),travel_exact q w hb β ρ⟩

/-- Direct displacement corollary, requiring no quantification over states. -/
theorem travel_norm (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ Δ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      Δ ≤ ‖view (path β ρ w h) h (meter a ρ j h) T - meter a ρ j h‖ := by
  obtain ⟨Δ,hΔ,_,_,ht⟩ := travel q w hb β ρ
  exact ⟨Δ,hΔ,ht.mono fun _ he => he.1⟩

open Quantum.TorusAtlas.Homogeneous.Einstein (ric components dual tidal)
open AntiWick.Infinite.Packet (Initialized)
open TorusSpace (Point)

/-- Either sign of the nonzero branch, any starting logarithmic scale, any
of the five shear directions, and an arbitrarily small nonzero kick. The
classical spacetime curvature, propagation, and quantum displacement refer
to the same window and solution. -/
theorem einstein_travel (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧ Nonempty (Gauge u) ∧
      ∀ j : Fin 5, ∀ d : ℝ, 0 < d →
        ∃ (p T ε : ℝ) (γ : ℝ → TorusAtlas.State),
          |p| < d ∧ p ≠ 0 ∧ 0 < T ∧ Launch u a j p T ε γ ∧
          reading j (u.q (γ 0)) < reading j (u.q (γ T)) ∧
          (∀ b : Gauge u, ∀ t : ℝ, |t| ≤ T → ∀ x : Point,
            (∀ i k, ric (components b γ) (dual b γ) i k (t,x) =
              (3*c^2/16) * components b γ i k (t,x)) ∧
            ∃ i j k l, tidal b γ (t,x) i j k l ≠ 0) ∧
          ∃ Δ > 0, ∃ κ > 0, ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
            (∀ h, IsSelfAdjoint (meter a ρ j h) ∧ ‖meter a ρ j h‖ ≤ 1) ∧
            (∃ ψ, Initialized (label β ρ γ 0) ψ ∧
              ∃ F, Osgood.Propagates T β ρ w F (label β ρ γ) ψ) ∧
            Travels β ρ w j T Δ κ := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,hb⟩ := Motion.valid_window u
  refine ⟨u,a,w,hb,TorusAtlas.gauge_exists u,?_⟩
  intro j d hd
  obtain ⟨p,T,ε,γ,hp,q⟩ := Motion.launch w j hd
  have ht := q.duration
  have hs := half_pos (speed_pos w.pos q.clock)
  refine ⟨p,T,ε,γ,hp,q.nonzero,ht,q,
    (moving_slot q (by simpa only [abs_zero] using ht.le) (abs_of_pos ht).le ht).1,?_,
    _,mul_pos hs ht,_,div_pos (pow_pos hs 2) (mul_pos (by norm_num : (0:ℝ) < 2) (pathPrice_pos w)),?_⟩
  · intro b t htime x
    exact ⟨(q.geometry b htime x).1,(q.geometry b htime x).2.1⟩
  intro β ρ
  obtain ⟨ψ,hi,F,_,hf⟩ := q.segment.prepared w hb β ρ
  exact ⟨fun h => ⟨Motion.Readout.hermitian a ρ j h,Motion.Readout.contraction a ρ j h⟩,
    ⟨ψ,hi,F,hf⟩,travel_exact q w hb β ρ⟩

#print axioms travel_exact
#print axioms travel
#print axioms travel_norm
#print axioms einstein_travel

end ADM.Slice
