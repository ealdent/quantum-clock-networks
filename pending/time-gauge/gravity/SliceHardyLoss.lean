import SliceHardyField
import SliceHardyMoves
import SliceHardyTangent

/-! # A first order mismatch in the compressed inverse and covariant metric -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}

open Family
variable {x : X} {R : Surface}


variable {P : ℝ → X → Op H} {f : ℝ → ℝ} {hf : Continuous f}
    {hb : ∃ C : ℝ, ∀ d, |f d| ≤ C}

/-- Compare the actual field with a global orbit only within the segment. -/
theorem component_loss (P : ℝ → X → Op H) (hc : ContinuousAt (P t) x)
    (hd : DifferentiableAt ℝ (fun r => P r x) t)
    (he : ∀ r, |r| ≤ T/2 → P r x = Shift.view r f hf hb)
    (ht : |t| < T/2) (hn : P 0 x ≠ P (T/2) x) :
    Loss (fun r y => compress embed (P r y)) t x := by
  have h0 : |(0:ℝ)| ≤ T/2 := by rw [abs_zero]; exact (abs_nonneg t).trans ht.le
  rw [he 0 h0,he _ (le_of_eq (abs_of_nonneg ((abs_nonneg t).trans ht.le)))] at hn
  exact loss P hc hd ((continuousAt_id.abs.eventually (gt_mem_nhds ht)).mono
    fun s hs => he s (le_of_lt hs)) hn

variable (b : Gauge u) (q : Launch u a j p T ε γ) (x : X)

theorem upper_loss (ht : |t| < T/2) :
    ∃ i, Loss (inverseReads (upperField (spacetime b (segment q) q.duration)) i) t x := by
  have hp := half_pos q.duration
  obtain ⟨i,k,hn⟩ := inverse_ne b q x (r := 0) (t := T/2)
    (by rw [abs_zero]; exact hp.le) (abs_of_pos hp).le hp
  refine ⟨(i,k),?_⟩
  exact component_loss (fun r y => tiltMatrix (spacetime b (segment q) q.duration r y) i k)
    (inverse_continuous b (segment q) q.duration t i k).continuousAt
    (deriv_upper b (segment q) q.duration x i k t)
    (fun _ hr => spacetime_view b (segment q) q.duration hr x i k) ht hn

theorem lower_loss (ht : |t| < T/2) :
    ∃ i, Loss (metricReads (lowerField (Family.tensor b (segment q) q.duration)) i) t x := by
  have hp := half_pos q.duration
  obtain ⟨i,k,hn⟩ := component_ne q b x (r := 0) (t := T/2)
    (by rw [abs_zero]; exact hp.le) (abs_of_pos hp).le hp
  refine ⟨(some i,some k),?_⟩
  exact component_loss (fun r y => Family.tensor b (segment q) q.duration r y (some i) (some k))
    (metric_continuous b (segment q) q.duration t (some i) (some k)).continuousAt
    (deriv_lower b (segment q) q.duration x (some i) (some k) t)
    (fun _ hr => tensor_view b (segment q) q.duration hr x (some i) (some k)) ht hn

#print axioms component_loss
#print axioms upper_loss
#print axioms lower_loss

end Hardy

end ADM.Slice
