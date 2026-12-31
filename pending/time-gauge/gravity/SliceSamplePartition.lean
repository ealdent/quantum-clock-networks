import SliceSampleCriterion
import SliceSampleAnomaly
import SliceSampleEinstein
import SliceBinaryGen

/-! # Every nontrivial positive-frequency partition fails the vacuum bracket test -/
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
open MeasureTheory Hardy Binary

theorem unsharp_binary {tag : ℝ → Bool} (hm : Measurable tag) :
    unsharp tag hm = weights (unsharp tag hm false) :=
  compressed_weights hm

/-- For two distinct vacuum offsets on the uncut window, exact closure
on three pulses already requires a trivial partition up to null sets. -/
theorem binary_partition (R : Bool → ℝ) (h : ℝ) (hh : h ≠ 0) (ht : |t| ≤ T/2)
    (hr : ∀ i, |t + R i| ≤ T/2) (hlt : R false < R true)
    {tag : ℝ → Bool} (hm : Measurable tag) :
    ¬ Passes (Direct.atlasBundle b (segment q) q.duration) (unsharp tag hm) R h ↔
      0 < volume {r | tag r = false} ∧ 0 < volume {r | tag r = false}ᶜ := by
  let D := Direct.atlasBundle b (segment q) q.duration
  have hz : jet (horizontal t) 0 ∈ D.patch.dom := horizontal_mem b (segment q) q.duration t 0
  have hh' : (D.chart (R false)).g (jet (horizontal t) 0).1 ≠
      (D.chart (R true)).g (jet (horizontal t) 0).1 :=
    metric_ne q b 0 ht (hr false) (hr true) hlt
  rw [unsharp_binary hm,passes_iff D _ _ hh hz hh']
  rw [eq_comm,← sub_eq_zero]
  exact (BinaryCell.proj_gate hm false).unsharp_iff

#print axioms unsharp_binary
#print axioms binary_partition

end Sample

end ADM.Slice
