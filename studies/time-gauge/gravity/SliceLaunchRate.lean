import SliceLaunchRateGauge

/-! # The actual horizontal frame and its pairwise ratios at launch -/
noncomputable section
namespace ADM.Slice.LaunchRate
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Homogeneous (datum datum_eq Pure)
open Quantum.Motion (Launch)
open TorusSpace (R eval)
open Real (exp)
open scoped Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ : ℝ} {j j₁ j₂ : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open Sample.Binary (coord)
open scoped Matrix

theorem lapse (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) :
    (Einstein.lapse b γ 0 x)⁻¹ = rate s c p :=
  initial_lapse (q.clock.inside 0 q.clock.start) q.clock.initial b x

theorem normal (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) :
    (Einstein.segmentFrame b (Signal.segment q)).n (jet (horizontal 0) x) =
      (rate s c p,0) := by
  rw [Einstein.segmentFrame,Einstein.normal_eq _ q.clock.start,lapse q,
    (q.clock.pure _ q.clock.start).axisTime_eq (q.clock.inside _ q.clock.start) b]
  simp [Prod.smul_mk]

theorem raised (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (l : Cov) :
    (Einstein.segmentFrame b (Signal.segment q)).up (jet (horizontal 0) x) l =
      exp (-(2*s)) • Einstein.components l := by
  have hd := q.clock.inside 0 q.clock.start
  have hb : (g (flat 0)).b = ADM.delta := by
    simpa only [flat_q,delta_act] using (g (flat 0)).reverse
  have hm : (g (u.z (γ 0))).b =
      exp (-(2*s)) • (ADM.delta : Tensor TorusSpace.R) := by
    rw [Atlas.z,initial_core hd q.clock.initial,initial_time q.clock.initial,
      EinsteinKinetic.scaled_b,hb,EinsteinKinetic.T_scale]
    rfl
  rw [Einstein.segmentFrame,Einstein.up_eq,hm]
  funext i
  simp [Matrix.mulVec,dotProduct,atPoint,ADM.delta,ite_mul,apply_ite]

theorem up (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (i : I) :
    (Einstein.segmentFrame b (Signal.segment q)).up (jet (horizontal 0) x) (coord i) i =
      exp (-(2*s)) := by
  rw [raised q]
  simp [Einstein.components,coord]

theorem ratio (q₁ : Launch u a j₁ p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j₂ p₂ T₂ ε₂ γ₂)
    (b₁ b₂ : Gauge u) (x : X) :
    Sample.Binary.ratio (Einstein.segmentFrame b₁ (Signal.segment q₁))
      (Einstein.segmentFrame b₂ (Signal.segment q₂)) (jet (horizontal 0) x) =
        rate s c p₂ / rate s c p₁ := by
  let z := jet (horizontal 0) x
  let f₁ := Einstein.segmentFrame b₁ (Signal.segment q₁)
  let f₂ := Einstein.segmentFrame b₂ (Signal.segment q₂)
  have h₁ : z ∈ f₁.dom := Einstein.segment_jet b₁ (Signal.segment q₁)
    (by rw [abs_zero]; exact q₁.duration.le) x
  have he : f₂.n z = (rate s c p₂ / rate s c p₁) • f₁.n z := by
    unfold f₁ f₂ z
    rw [normal q₁,normal q₂]
    simp [Prod.smul_mk,div_mul_cancel₀ _ (rate_pos s u.branch p₁).ne']
  change -(f₁.g z.1 (f₁.n z) (f₂.n z)) = _
  rw [he,map_smul,f₁.unit z h₁,smul_eq_mul,mul_neg_one,neg_neg]

#print axioms lapse
#print axioms normal
#print axioms raised
#print axioms up
#print axioms ratio
end ADM.Slice.LaunchRate
