import SliceBranchBornDetector
import TorusGravitonSampleBound

/-! # Coherent branch probabilities for the physical binomial measurement -/
noncomputable section
namespace ADM.Slice.Branch
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.AntiWick.Infinite (End)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {K : End} {n : ℕ} {x y : Sample.Hilbert} {α β : ℂ} {ε : ℝ}

def sampleDetector (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n : ℕ) :
    Resolve.Detector (Fin (n+1)) Sample.Hilbert where
  value := Sample.raw n
  effect := Sample.measurement K n
  total := (Sample.povm ha hc n).total
  positive := (Sample.povm ha hc n).positive
  self := (Sample.povm ha hc n).selfadjoint

theorem sample_tight (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (hn : Sample.ev y (Sample.event K n S) ≤ ε) :
    let z := α • x + β • y
    |‖z‖^2 - 1| ≤ 2 * Real.sqrt ε ∧
    |Sample.ev z (Sample.event K n S) - ‖α‖^2| ≤ ε + Real.sqrt ε ∧
    |Sample.ev (normalized z) (Sample.event K n S) - ‖α‖^2| ≤ ε + Real.sqrt ε :=
  separated ((sampleDetector ha hc n).event_self S) ((sampleDetector ha hc n).event_bounds S)
    hx hy hw hp hn

theorem sample_split (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (hn : Sample.ev y (Sample.event K n S) ≤ ε) :
    let z := α • x + β • y
    |‖z‖^2 - 1| ≤ 2 * Real.sqrt ε ∧
    |Sample.ev z (Sample.event K n S) - ‖α‖^2| ≤ ε + Real.sqrt ε ∧
    |Sample.ev (normalized z) (Sample.event K n S) - ‖α‖^2| ≤ ε + 3 * Real.sqrt ε := by
  obtain ⟨h₀,h₁,h₂⟩ := sample_tight ha hc S hx hy hw hp hn
  exact ⟨h₀,h₁,h₂.trans (by linarith only [Real.sqrt_nonneg ε])⟩

theorem sample_both (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hx : Sample.ev x (Sample.event K n S) ≤ ε) (hy : Sample.ev y (Sample.event K n S) ≤ ε) :
    Sample.ev (α • x + β • y) (Sample.event K n S) ≤ 2 * ε :=
  both (A:=Sample.event K n S) (fun v => (Sample.event_range ha hc n v S).1) hw hx hy

theorem sample_both_normalized (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hx : Sample.ev x (Sample.event K n S) ≤ ε) (hy : Sample.ev y (Sample.event K n S) ≤ ε)
    (hz : 1/2 ≤ ‖α • x + β • y‖^2) :
    Sample.ev (normalized (α • x + β • y)) (Sample.event K n S) ≤ 4 * ε :=
  both_normalized (A:=Sample.event K n S) (fun v => (Sample.event_range ha hc n v S).1) hw hx hy hz

theorem sample_sub (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) {S T : Finset (Fin (n+1))}
    (hst : T ⊆ S) (hx : ‖x‖ = 1) (hn : Sample.ev y (Sample.event K n S) ≤ ε) :
    ‖⟪x,Sample.event K n T y⟫_ℂ‖ ≤ Real.sqrt ε :=
  detector_sub (sampleDetector ha hc n) hst hx hn

theorem sample_cross (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (hn : Sample.ev y (Sample.event K n S) ≤ ε) (T : Finset (Fin (n+1))) :
    ‖⟪x,Sample.event K n T y⟫_ℂ‖ ≤ 2 * Real.sqrt ε :=
  detector_cross (sampleDetector ha hc n) (S:=S) hx hy hp hn T

theorem sample_mix (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (hn : Sample.ev y (Sample.event K n S) ≤ ε) (T : Finset (Fin (n+1))) :
    |Sample.ev (normalized (α • x + β • y)) (Sample.event K n T) -
      (‖α‖^2 * Sample.ev x (Sample.event K n T) +
       ‖β‖^2 * Sample.ev y (Sample.event K n T))| ≤ 2 * Real.sqrt ε :=
  detector_mix (sampleDetector ha hc n) (S:=S) hx hy hw hp hn T

#print axioms sample_tight
#print axioms sample_split
#print axioms sample_both
#print axioms sample_both_normalized
#print axioms sample_sub
#print axioms sample_cross
#print axioms sample_mix
end ADM.Slice.Branch
