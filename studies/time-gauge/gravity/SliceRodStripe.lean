import SliceRodStripeSignal

/-! # A relative rod clock on a moving vacuum stripe -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Motion.Moving (Segment Corresponds LocalBounds Speed Reads local_bounds)
variable {us : Atlas s (-4*H)} {K C V : ℝ}

/-- The meter and the preparation are fixed before observation. The finite
measurement reads signed time and any continuous postprocessing of it. -/
theorem clock (q : Segment us a T ε γ) (h : LocalBounds us a K C) (hv : Speed us T γ V)
    (hi : γ 0 = Stripe.data s H p) (hp : Stripe.SmallWave p) (hn : p ≠ 0)
    (hT : 0 < T) (b : Gauge us) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    let f := signal β ρ h.window γ
    (∀ t ∈ Ioo (-ε) ε, ∀ x v w, Spacetime.Geometry.ricci b γ t x v w =
      3*H^2 * Homogeneous.line b (γ t) x v w) ∧
    (Stripe.scalar4 b γ 0 Stripe.node < 0 ∧ 0 < Stripe.scalar4 b γ 0 0) ∧
    Corresponds h.window T ε γ ∧ (∃ ψ, Initialized (Motion.label β ρ γ 0) ψ) ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ T ∧ StrictMonoOn f (Icc (-r) r) ∧ f 0 = 0 ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ r →
        Reads h.window β ρ R γ (sensor β ρ h.window) f := by
  have h0 : LatticeExact.Vacuum (-4*H) (us.z (γ 0)) (us.W (γ 0)) := by
    have hd := (q.solution _ (q.in_time q.zero)).1
    rw [hi] at hd ⊢
    exact Stripe.vacuum hd
  obtain ⟨ψ,hiψ,_⟩ := q.prepared h.window h.one h.control (q.transport h hv) h0 β ρ
  obtain ⟨hEin,hWeyl⟩ := q.stripe_spacetime hi hp hn b
  obtain ⟨r,hr,ht,hc,hm,hz,_⟩ := local_clock β ρ h.window q hi hp hn hT
  refine ⟨hEin,hWeyl,q.corresponds h hv,⟨ψ,hiψ⟩,r,hr,ht,hm,hz,?_⟩
  intro R hR hRr
  have hRT := hRr.trans ht
  have hsub := Icc_subset_Icc (neg_le_neg hRr) hRr
  exact ((q.restrict hR hRT).corresponds h (hv.restrict hRT)).reads hR
    (sensor_cont _ _ _) (sensor_cap _ _ _) (fun _ ht => sensor_label _ _ _ q (ht.trans hRT))
    (hc.mono hsub) (hm.mono hsub)

/-- A single small window supports all eligible stripe developments in the atlas,
with no trajectory dependence in the sensor. -/
theorem small_windows (us : Atlas s (-4*H)) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ w : Window us a, ∀ {T ε p : ℝ} {γ : ℝ → TorusAtlas.State},
      Segment us a T ε γ → (∃ V, Speed us T γ V) → γ 0 = Stripe.data s H p →
      Stripe.SmallWave p → p ≠ 0 → 0 < T →
      ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
        let f := signal β ρ w γ
        ∃ R : ℝ, 0 < R ∧ R ≤ T ∧ StrictMonoOn f (Icc (-R) R) ∧ f 0 = 0 ∧
          Reads w β ρ R γ (sensor β ρ w) f := by
  obtain ⟨K,C,h⟩ := local_bounds us
  filter_upwards [h] with a ha
  refine ⟨ha.window,?_⟩
  rintro T ε p γ q ⟨V,hv⟩ hi hp hn hT β ρ
  obtain ⟨b⟩ := TorusAtlas.gauge_exists us
  obtain ⟨_,_,_,_,R,hR,ht,hm,hz,hr⟩ := clock q ha hv hi hp hn hT b β ρ
  exact ⟨R,hR,ht,hm,hz,hr R hR.le le_rfl⟩

#print axioms clock
#print axioms small_windows
end ADM.Slice.Rod.StripeClock
