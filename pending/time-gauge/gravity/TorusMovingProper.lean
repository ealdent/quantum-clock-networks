import TorusMovingFlowSegment
import TorusStripe

/-! # Observer proper time with nonzero shift -/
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
variable {H p R : ℝ} {us : Atlas s (-4*H)} {S : Finset Site}

open Homogeneous (line line_eq line_smooth spatial_eq path_regular)

/-- Signed proper time at fixed chart position, accounting for any shift.
Its interpretation as a clock is restricted to timelike intervals. -/
def coordinateTime (b : Gauge u) (γ : ℝ → Input) (x : Point) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, sqrt (-line b (γ r) x (1,0) (1,0))

theorem coordinateTime_zero (b : Gauge u) (γ : ℝ → Input) (x : Point) :
    coordinateTime b γ x 0 = 0 := by simp [coordinateTime]

namespace Segment

variable (q : Segment u a T ε γ) (b : Gauge u) (x : Point)
include q

theorem line_continuous :
    ContinuousOn (fun r => line b (γ r) x (1,0) (1,0)) (Ioo (-ε) ε) := by
  intro r hr
  have h := line_smooth (path_regular b (q.solution r hr).1 (q.smooth r hr)) (1,0) (1,0) x
  exact (h.continuousAt.comp (f := fun t : ℝ => (t,x))
    (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

theorem coordinateTime_rate (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (coordinateTime b γ x) (sqrt (-line b (γ t) x (1,0) (1,0))) t := by
  have hc := (q.line_continuous b x).neg.sqrt
  have hs : uIcc 0 t ⊆ Ioo (-ε) ε :=
    (ordConnected_Ioo : OrdConnected (Ioo (-ε) ε)).uIcc_subset (q.in_time q.zero) ht
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem coordinateTime_continuous :
    ContinuousOn (coordinateTime b γ x) (Ioo (-ε) ε) :=
  fun _ ht => (q.coordinateTime_rate b x ht).continuousAt.continuousWithinAt

theorem coordinateTime_strict (hr : R ≤ T)
    (h : ∀ r ∈ Icc (-R) R, line b (γ r) x (1,0) (1,0) < 0) :
    StrictMonoOn (coordinateTime b γ x) (Icc (-R) R) := by
  have he : Icc (-R) R ⊆ Ioo (-ε) ε :=
    fun _ ht => q.in_time ((abs_le.mpr ht).trans hr)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((q.coordinateTime_continuous b x).mono he)
  intro r ht
  have hw := interior_subset ht
  rw [(q.coordinateTime_rate b x (he hw)).deriv]
  exact Real.sqrt_pos.mpr (neg_pos.mpr (h _ hw))

end Segment

theorem stripe_origin (b : Gauge us) (hd : Ball s us.t (Stripe.data s H p))
    (hp : Stripe.SmallWave p) :
    line b (Stripe.data s H p) 0 (1,0) (1,0) = -(Stripe.factor p / H)^2 := by
  obtain ⟨hN,hX⟩ := Stripe.gauge hd hp b
  have hx : (fun i => eval 0 (b.shift (Stripe.data s H p) i)) = (0 : Point) := by
    rw [hX]
    funext i
    fin_cases i <;> simp [Stripe.shift,Stripe.axial,Stripe.offset,sn_eval,map_smul]
  simp [line_eq,spatial_eq,hN,Stripe.lapse,Helix.eval_constField,hx]

theorem Segment.stripe_origin_rate (q : Segment us a T ε γ) (b : Gauge us)
    (hi : γ 0 = Stripe.data s H p) (hp : Stripe.SmallWave p) (hn : p ≠ 0) :
    line b (γ 0) 0 (1,0) (1,0) < 0 ∧
    deriv (coordinateTime b γ 0) 0 = Stripe.factor p / |H| ∧
    deriv (coordinateTime b γ 0) 0 < 1 / |H| := by
  have hd := (q.solution _ (q.in_time q.zero)).1
  have hh := Stripe.branch us
  have hf := Stripe.factor_pos p
  rw [hi] at hd
  rw [(q.coordinateTime_rate b 0 (q.in_time q.zero)).deriv,hi]
  rw [stripe_origin b hd hp,neg_neg,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos hf]
  exact ⟨neg_lt_zero.mpr (sq_pos_of_ne_zero (div_ne_zero hf.ne' hh)),rfl,
    div_lt_div_of_pos_right (Stripe.factor_lt hn) (abs_pos.mpr hh)⟩
#print axioms coordinateTime_zero
#print axioms Segment.line_continuous
#print axioms Segment.coordinateTime_rate
#print axioms Segment.coordinateTime_continuous
#print axioms Segment.coordinateTime_strict
#print axioms stripe_origin
#print axioms Segment.stripe_origin_rate

end ADM.Quantum.Motion.Moving
