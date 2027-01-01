import TorusMovingLocal
import TorusMovingWeyl

/-! # Signed quantum time on a stripe with opposite Weyl signs -/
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

/-- Localization, preparation, geometry and calibration share one trajectory.
Existence of the analytic Hamiltonian development is a separate question. -/
theorem stripe_clock (q : Segment us a T ε γ) (h : LocalBounds us a K C) (hv : Speed us T γ V)
    (hi : γ 0 = Stripe.data s H p) (hp : Stripe.SmallWave p) (hn : p ≠ 0)
    (hT : 0 < T) (hS : Stripe.stripeSites ⊆ S) (b : Gauge us)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    let A := Stripe.sensor β ρ h.window S
    let f := fun t => gain A * stripeSignal β ρ h.window S γ t
    (∀ t ∈ Ioo (-ε) ε, ∀ x v w, Spacetime.Geometry.ricci b γ t x v w =
      3*H^2 * line b (γ t) x v w) ∧
    Corresponds h.window T ε γ ∧
    (∃ ψ, Initialized (label β ρ γ 0) ψ) ∧
    deriv (coordinateTime b γ 0) 0 = Stripe.factor p / |H| ∧
    deriv (coordinateTime b γ 0) 0 < 1 / |H| ∧
    ∃ R : ℝ, 0 < R ∧ R ≤ T ∧
      (∀ t ∈ Icc (-R) R, (Stripe.scalar4 b γ t Stripe.node < 0 ∧
        0 < Stripe.scalar4 b γ t 0) ∧ line b (γ t) 0 (1,0) (1,0) < 0) ∧
      StrictMonoOn (coordinateTime b γ 0) (Icc (-R) R) ∧
      StrictMonoOn f (Icc (-R) R) ∧ f 0 = 0 ∧
      Reads h.window β ρ R γ (A.scale (gain A)) f := by
  have h0 : LatticeExact.Vacuum (-4*H) (us.z (γ 0)) (us.W (γ 0)) := by
    have hd := (q.solution _ (q.in_time q.zero)).1
    rw [hi] at hd ⊢
    exact Stripe.vacuum hd
  obtain ⟨ψ,hiψ,_⟩ := q.prepared h.window h.one h.control (q.transport h hv) h0 β ρ
  obtain ⟨_,hd,hd'⟩ := q.stripe_origin_rate b hi hp hn
  exact ⟨(q.stripe_spacetime hi hp hn b).1,q.corresponds h hv,⟨ψ,hiψ⟩,hd,hd',
    stripe_local q h hv hi hp hn b hT hS β ρ (q.stripe_weyl hi hp hn b)⟩

/-- The estimated Weyl contraction and the signed time use the same outcome. -/
theorem Reads.weyl (q : Segment us a T ε γ) (b : Gauge us) (x : Point)
    {w : Window us a} {F : Detector} {f : ℝ → ℝ}
    (hR : R ≤ T) (hread : Reads w β ρ R γ F f)
    (hl : Localized (label β ρ γ 0) ψ) {η : ℝ} (hη : 0 < η) :
    UniformZero (𝓝[>] 0) R (fun hbar t =>
      OneShot.failure R f (fun r => Stripe.scalar4 b γ r x) (observable F hbar)
        (Sample.resolution hbar) (packetState β ρ w ψ hbar t) t η) :=
  hread.2 ψ hl _ ((q.scalar4_continuousOn b x).mono
    fun _ ht => q.in_time ((abs_le.mpr ht).trans hR)) η hη
#print axioms stripe_clock
#print axioms Reads.weyl

end ADM.Quantum.Motion.Moving
