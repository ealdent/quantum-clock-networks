import HorizontalGaugeWords
import HorizontalGaugeVector

/-! # No nonzero state for the smeared bounded tests

The polynomial core is specified at the smoothed level. Every entry
and first response has a deterministic bound at each fixed polynomial
and at all smoothing scales. -/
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

structure Experiment (μ : Measure Ω) where
  U : Ω → Data
  b : Ω → Data
  Y : Ω → Data
  a : Ω → Data
  ha : ∀ z y, 0 < a z y ∧ a z y ≤ 1
  hb : ∀ z y, 0 < b z y ∧ b z y ≤ 1
  r : ℕ
  x : V
  v : V
  sound : ∀ᵐ z ∂μ, Reads r x v (U z) (b z) (Y z x)
  sample : ℕ → Ω → Values
  velocity : ℕ → Ω → Values
  meas : ∀ k i, Measurable fun z => sample k z i
  rate : ∀ k i, Measurable fun z => velocity k z i
  bound : ∀ k z i, |sample k z i| ≤ cap i.1 ∧ |velocity k z i| ≤ cap i.1
  values : ∀ᵐ z ∂μ, ∀ i, Tendsto (fun k => sample k z i) atTop
    (𝓝 (input (U z) (b z) (Y z) i))
  speeds : ∀ᵐ z ∂μ, ∀ i, Tendsto (fun k => velocity k z i) atTop
    (𝓝 (change (U z) (Y z) (a z) i))

namespace Experiment
variable (e : Experiment μ)

def point (z : Ω) := input (e.U z) (e.b z) (e.Y z)
def direction (z : Ω) := change (e.U z) (e.Y z) (e.a z)

def poly : Tests Ω where
  ok f g := ∃ P : Expr, (fun z => P.value (e.point z)) = f ∧
    (fun z => P.rate (e.point z) (e.direction z)) = g
  number k := ⟨.number k,rfl,rfl⟩
  add := by
    rintro _ _ _ _ ⟨P,rfl,rfl⟩ ⟨Q,rfl,rfl⟩
    exact ⟨.plus P Q,rfl,rfl⟩
  mul := by
    rintro _ _ _ _ ⟨P,rfl,rfl⟩ ⟨Q,rfl,rfl⟩
    exact ⟨.times P Q,rfl,rfl⟩
  bound := by
    rintro _ _ ⟨P,rfl,rfl⟩
    exact ⟨P.size,fun z => (P.bound (caps (U:=e.U z) (Y:=e.Y z) (e.ha z) (e.hb z))).1⟩

theorem carrier : Carrier e.poly e.U e.b where
  inv y := ⟨.slot (.denom,y),rfl,rfl⟩
  num y := ⟨.slot (.numer,y),rfl,rfl⟩
  held y := ⟨.slot (.still,y),rfl,rfl⟩

def trial (k : ℕ) (P : Expr) (z : Ω) := P.value (e.sample k z)
def response (k : ℕ) (P : Expr) (z : Ω) := P.rate (e.sample k z) (e.velocity k z)

theorem no_polynomial {w p : Ω → ℝ} (hw : Integrable w μ) (hp : Integrable p μ)
    (hp0 : 0 ≤ᵐ[μ] p) (hn : ¬ p =ᵐ[μ] 0) :
    ¬ ∀ k P, (∫ z, e.trial k P z * w z ∂μ) = ∫ z, e.response k P z * p z ∂μ := by
  intro h
  apply no_equation e.carrier e.sound (fun z => e.ha z e.x)
    (fun n => ⟨.slot (.target n,e.x),rfl,rfl⟩) hw hp hp0 hn
  rintro _ _ ⟨P,rfl,rfl⟩
  have he (k : ℕ) : Equation μ w p (e.trial k P) (e.response k P) :=
    ⟨(P.meas (e.meas k) (e.rate k)).1.aestronglyMeasurable,
      (P.meas (e.meas k) (e.rate k)).2.aestronglyMeasurable,h k P⟩
  apply Equation.limit hw hp he (fun k z => (P.bound (e.bound k z)).1)
    (fun k z => (P.bound (e.bound k z)).2)
  · filter_upwards [e.values,e.speeds] with z h1 h2
    exact (P.limit h1 h2).1
  · filter_upwards [e.values,e.speeds] with z h1 h2
    exact (P.limit h1 h2).2

theorem no_vector {x : State μ} (hx : x ≠ 0) (D : State μ) :
    ¬ ∀ k P, ∃ y t : State μ, ActsOn x y (e.trial k P) ∧ ActsOn x t (e.response k P) ∧
      (⟪D,y⟫_ℂ).re = (⟪x,t⟫_ℂ).re := by
  intro h
  have h0 : 0 ≤ᵐ[μ] overlap x x := by
    rw [overlap_self]
    exact Eventually.of_forall fun _ => sq_nonneg _
  apply e.no_polynomial (overlap_integrable D x) (overlap_integrable x x)
    h0 (overlap_nonzero x hx)
  intro k P
  obtain ⟨y,t,hy,ht,he⟩ := h k P
  rw [(hy.equals D).2,(ht.equals x).2,he]

end Experiment
#print axioms Experiment.carrier
#print axioms Experiment.no_polynomial
#print axioms Experiment.no_vector
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
