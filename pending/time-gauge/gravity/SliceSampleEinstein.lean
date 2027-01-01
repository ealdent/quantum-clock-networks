import SliceDirectClock

/-! # Separation of actual vacuum metrics by the two history readings -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Family
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment)
variable {s c a T ε p t r u' : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
  (q : Launch u a j p T ε γ) (b : Gauge u)

/-- The common patch does not change the sampled covariant metric. -/
theorem sampled_metric (x : X) (ht : |t| ≤ T/2) (hr : |t+r| ≤ T/2)
    (i k : TiltIndex) :
    ((Direct.atlasBundle b (segment q) q.duration).chart r).g (t,x)
        (tiltAxis i) (tiltAxis k) =
      Fiber.covSignal b γ T x i k (t+r) := by
  change lower b (segment q) q.duration x t r i k = _
  rw [lower_eval,cov,cut_index q.duration ht,cut_eq q.duration hr]

/-- Strictly ordered clock readings separate the two ambient metrics at
this same event, in any normalized gauge. -/
theorem metric_ne (x : X) (ht : |t| ≤ T/2) (hr : |t+r| ≤ T/2) (hs : |t+u'| ≤ T/2)
    (hlt : r < u') :
    ((Direct.atlasBundle b (segment q) q.duration).chart r).g (t,x) ≠
      ((Direct.atlasBundle b (segment q) q.duration).chart u').g (t,x) := by
  intro he
  have h := Signal.mix_strict q b x (r := t+r) (t := t+u')
    (by linarith [q.duration]) (by linarith [q.duration]) (by linarith)
  simp only [Signal.mix,← sampled_metric q b x ht hr,← sampled_metric q b x ht hs,he] at h
  exact lt_irrefl _ h

#print axioms sampled_metric
#print axioms metric_ne

end Sample

end ADM.Slice
