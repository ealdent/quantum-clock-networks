import TorusMovingStripe
import TorusMovingProper

/-! # A timelike observer and a finite measurement on a stripe -/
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

open TorusAtlas TorusSpace
open Osgood.Pair
variable {H p R : ℝ} {us : Atlas s (-4*H)} {S : Finset Site}

open Homogeneous (line Tangent)

variable (q : Segment us a T ε γ) (h : LocalBounds us a K C) (hv : Speed us T γ V)
  (hi : γ 0 = Stripe.data s H p) (hp : Stripe.SmallWave p) (hn : p ≠ 0)
  (b : Gauge us)

include q hi hp hn

theorem Segment.stripe_timelike :
    ∀ᶠ t in 𝓝 (0:ℝ), line b (γ t) 0 (1,0) (1,0) < 0 := by
  have hc := (q.line_continuous b 0).continuousAt (isOpen_Ioo.mem_nhds (q.in_time q.zero))
  exact hc.eventually (gt_mem_nhds (q.stripe_origin_rate b hi hp hn).1)

theorem Segment.stripe_spacetime :
    (∀ t ∈ Ioo (-ε) ε, ∀ x v w, Spacetime.Geometry.ricci b γ t x v w =
      3*H^2 * line b (γ t) x v w) ∧
      Stripe.scalar4 b γ 0 Stripe.node < 0 ∧ 0 < Stripe.scalar4 b γ 0 0 :=
  Stripe.einstein_stripe q.solution isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (q.smooth t ht).contDiffWithinAt) (q.in_time q.zero) hi hp hn b

include h hv

/-- A local readout that accommodates any further open restriction at launch. -/
theorem stripe_local (hT : 0 < T) (hS : Stripe.stripeSites ⊆ S)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {P : ℝ → Prop} (he : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    let A := Stripe.sensor β ρ h.window S
    let f := fun t => gain A * stripeSignal β ρ h.window S γ t
    ∃ R : ℝ, 0 < R ∧ R ≤ T ∧
      (∀ t ∈ Icc (-R) R, P t ∧ line b (γ t) 0 (1,0) (1,0) < 0) ∧
      StrictMonoOn (coordinateTime b γ 0) (Icc (-R) R) ∧
      StrictMonoOn f (Icc (-R) R) ∧ f 0 = 0 ∧
      Reads h.window β ρ R γ (A.scale (gain A)) f := by
  obtain ⟨r,hr,ht,hm,hz,hrd⟩ := q.stripe_reads h hv β ρ hT hi hp hn hS
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (he.and (q.stripe_timelike hi hp hn b))
  let R := min r (δ/2)
  have hR : 0 < R := lt_min hr (half_pos hδ)
  have hrR : R ≤ r := min_le_left _ _
  have hRT := hrR.trans ht
  have hh : ∀ t ∈ Icc (-R) R, P t ∧ line b (γ t) 0 (1,0) (1,0) < 0 := by
    intro t h
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr h).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  exact ⟨R,hR,hRT,hh,q.coordinateTime_strict b 0 hRT (fun t ht => (hh t ht).2),
    hm.mono (Icc_subset_Icc (neg_le_neg hrR) hrR),hz,hrd R hR.le hrR⟩

omit hi hp hn hv in
theorem Reads.coordinate {F : Detector} {f : ℝ → ℝ}
    (hR : R ≤ T) (hread : Reads h.window β ρ R γ F f)
    (hl : Localized (label β ρ γ 0) ψ) {η : ℝ} (hη : 0 < η) :
    UniformZero (𝓝[>] 0) R (fun hbar t =>
      OneShot.failure R f (coordinateTime b γ 0) (observable F hbar) (Sample.resolution hbar)
        (packetState β ρ h.window ψ hbar t) t η) :=
  hread.2 ψ hl _ ((q.coordinateTime_continuous b 0).mono
    fun _ ht => q.in_time ((abs_le.mpr ht).trans hR)) η hη
#print axioms Segment.stripe_timelike
#print axioms Segment.stripe_spacetime
#print axioms stripe_local
#print axioms Reads.coordinate

end ADM.Quantum.Motion.Moving
