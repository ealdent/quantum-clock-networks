import SliceBranchPinchLaw
import SliceBranchBornVariation

/-! # Sharp-branch pinching of the physical binomial clock POVM -/
noncomputable section
namespace ADM.Slice.Branch
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.AntiWick.Infinite (End)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {P K : End} {n : ℕ} {x y : Sample.Hilbert} {α β : ℂ} {ε η : ℝ}

/-- The initial binary result is not included in the returned label. -/
def pinched (P : End) (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (K : End) (n : ℕ)
    (k : Fin (n+1)) : End := pinch P U (Sample.measurement K n k)

theorem pinched_povm (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (n : ℕ) : Sample.IsPOVM (pinched P U K n) := by
  let D := pinchDetector hP hPP U (sampleDetector ha hc n)
  exact ⟨D.self,D.positive,D.total⟩

theorem pinched_commute (hPP : P*P=P) (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert)
    (K : End) (n : ℕ) (k : Fin (n+1)) : Commute (pinched P U K n k) P :=
  pinch_commute hPP U _

theorem pinched_event (P : End) (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert)
    (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (T : Finset (Fin (n+1))) :
    (∑ k ∈ T, pinched P U K n k) = pinch P U (Sample.event K n T) :=
  pinch_sum U (sampleDetector ha hc n) P T

/-- Bound for every event, including choices that depend on the resolution. -/
theorem pinched_mix (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (T : Finset (Fin (n+1))) :
    |Sample.ev (normalized (α • x + β • y)) (∑ k ∈ T, pinched P U K n k) -
      (‖α‖^2 * Sample.ev (U x) (Sample.event K n T) +
       ‖β‖^2 * Sample.ev (U y) (Sample.event K n T))| ≤ 3*ε := by
  rw [pinched_event P U ha hc]
  exact pinch_mix U (sampleDetector ha hc n) hP hPP hx hy hw hp hn T

/-- Uniform ℓ¹ error for the full joint branch and clock readout. -/
theorem pinched_tagged (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    ∑ k : Bool × Fin (n+1), |Sample.ev (normalized (α • x + β • y))
        ((jointDetector hP hPP U (sampleDetector ha hc n)).effect k) -
      (if k.1 then ‖α‖^2 * Sample.prob K n (U x) k.2
       else ‖β‖^2 * Sample.prob K n (U y) k.2)| ≤ 8*ε :=
  tagged_variation U (sampleDetector ha hc n) hP hPP hx hy hw hp hn

theorem pinched_variation_sharp (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    ∑ k, |Sample.ev (normalized (α • x + β • y)) (pinched P U K n k) -
      (‖α‖^2 * Sample.prob K n (U x) k + ‖β‖^2 * Sample.prob K n (U y) k)| ≤ 6*ε :=
  pinch_variation U (sampleDetector ha hc n) hP hPP hx hy hw hp hn

theorem pinched_variation (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    ∑ k, |Sample.ev (normalized (α • x + β • y)) (pinched P U K n k) -
      (‖α‖^2 * Sample.prob K n (U x) k + ‖β‖^2 * Sample.prob K n (U y) k)| ≤ 8*ε :=
  (pinched_variation_sharp hP hPP U ha hc hx hy hw hp hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) ((norm_nonneg _).trans hp))

/-- Direct versus pinched readout under a distinct, late separation hypothesis. -/
theorem direct_pinched (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (S : Finset (Fin (n+1)))
    (hs : 1-η ≤ Sample.ev (U x) (Sample.event K n S))
    (ht : Sample.ev (U y) (Sample.event K n S) ≤ η) :
    let v := normalized (α • x + β • y)
    ∑ k, |Sample.prob K n (U v) k - Sample.ev v (pinched P U K n k)| ≤
      4*Real.sqrt η + 6*ε := by
  let m := fun k => ‖α‖^2 * Sample.prob K n (U x) k + ‖β‖^2 * Sample.prob K n (U y) k
  let v := normalized (α • x + β • y)
  have he : U v = normalized (α • U x + β • U y) := by
    unfold v normalized
    rw [map_smul,← LinearIsometryEquiv.norm_map U (α • x + β • y),map_add,map_smul,map_smul]
  have hu : ∑ k, |Sample.prob K n (U v) k - m k| ≤ 4*Real.sqrt η := by
    rw [he]
    exact sample_variation ha hc S ((U.norm_map x).trans hx) ((U.norm_map y).trans hy) hw hs ht
  have hv : ∑ k, |Sample.ev v (pinched P U K n k) - m k| ≤ 6*ε :=
    pinched_variation_sharp hP hPP U ha hc hx hy hw hp hn
  refine le_trans ?_ (add_le_add hu hv)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_sub_comm (Sample.ev v _)]
  exact abs_sub_le _ _ _

#print axioms pinched_povm
#print axioms pinched_commute
#print axioms pinched_mix
#print axioms pinched_tagged
#print axioms pinched_variation_sharp
#print axioms pinched_variation
#print axioms direct_pinched
end ADM.Slice.Branch
