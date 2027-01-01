import HorizontalGaugePosition

/-! # From a two-component position law to the single-state test

The only probabilistic input besides measurability is the joint
leading law at one point and direction. The other assumptions are
ordinary continuity and strict positivity of F and v. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure MetricLaw (μ : Measure Ω) where
  d : Ω → Data
  f : Ω → Data
  hd : ∀ z x, 0 < d z x
  hf : ∀ z x, 0 < f z x
  dv : ∀ z, Continuous (d z)
  fv : ∀ z, Continuous (f z)
  dm : Measurable (Function.uncurry d)
  fm : Measurable (Function.uncurry f)
  r : ℕ
  x : V
  v : V
  leading : ∀ᵐ z ∂μ, Leading r x v (d z) (f z)

def Smoothing.measure (s : Smoothing) (k : ℕ) (d f : Data) : Values :=
  fun i => s.mean k i.2 (fun y => valueAt (d y) (f y) i.1)
def Smoothing.velocity (s : Smoothing) (k : ℕ) (d f : Data) : Values :=
  fun i => s.mean k i.2 (fun y => rateAt (d y) (f y) i.1)

def MetricLaw.experiment (m : MetricLaw μ) (s : Smoothing) : Experiment μ where
  U z y := linear (m.d z y) (m.f z y)
  b z y := fixedPart (m.d z y) (m.f z y)
  Y z y := target (m.d z y) (m.f z y)
  a z y := sat (m.f z y)
  ha z y := sat_pos (m.hf z y)
  hb z y := sat_pos (mul_pos (mul_pos (m.hd z y) (m.hd z y)) (m.hf z y))
  r := m.r
  x := m.x
  v := m.v
  sound := m.leading.mono fun z h => h.read (m.hd z m.x) (m.hf z m.x)
  sample k z := s.measure k (m.d z) (m.f z)
  velocity k z := s.velocity k (m.d z) (m.f z)
  meas k i := s.measurable (a:=fun z y => valueAt (m.d z y) (m.f z y) i.1)
    (measurable_at m.dm m.fm i.1).1 k i.2
  rate k i := s.measurable (a:=fun z y => rateAt (m.d z y) (m.f z y) i.1)
    (measurable_at m.dm m.fm i.1).2 k i.2
  bound k z i := ⟨s.bound (fun y => (pointwise_bound (m.hd z y) (m.hf z y) i.1).1) k i.2,
    s.bound (fun y => (pointwise_bound (m.hd z y) (m.hf z y) i.1).2) k i.2⟩
  values := Eventually.of_forall fun z i => by
    rcases i with ⟨k,x⟩
    have h := s.tends (continuous_at (m.dv z) (m.fv z) (m.hd z) (m.hf z) k).1
      (fun y => (pointwise_bound (m.hd z y) (m.hf z y) k).1) x
    cases k <;> exact h
  speeds := Eventually.of_forall fun z i => by
    rcases i with ⟨k,x⟩
    have h := s.tends (continuous_at (m.dv z) (m.fv z) (m.hd z) (m.hf z) k).2
      (fun y => (pointwise_bound (m.hd z y) (m.hf z y) k).2) x
    cases k <;> exact h

open Slice.Pair
/-- Equality as forms at one vector already fails. The bounded
operator A may in particular be the average of qᵢᵢ/(1+qᵢᵢ).
The quantity on the right is expressed directly in the samples. -/
theorem MetricLaw.no_lapse (m : MetricLaw μ) (s : Smoothing)
    {D : Submodule ℂ (State μ)} (H : D →ₗ[ℂ] State μ)
    (hH : ∀ x y : D, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (ha : IsSelfAdjoint A)
    (x ax : D) (hx : x.val ≠ 0) (had : ax.val = A x.val) :
    ¬ ∀ k (P : Expr), ∃ y : D,
      ActsOn x.val y.val (fun z => P.value (s.measure k (m.d z) (m.f z))) ∧
      2 * ((⟪H x,A y.val⟫_ℂ).re - (⟪A x.val,H y⟫_ℂ).re) =
        -2 * (∫ z, P.rate (s.measure k (m.d z) (m.f z)) (s.velocity k (m.d z) (m.f z))
          * ‖x.val z‖^2 ∂μ) :=
  (m.experiment s).no_form H hH A ha x ax hx had

#print axioms MetricLaw.experiment
#print axioms MetricLaw.no_lapse
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
