import SliceEndpointBase
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Identifying each coefficient of the local ordered equation -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint



theorem scalars_unique {a b : ℕ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ∃ v, HasSum (fun n => a n * t^n) v ∧
      HasSum (fun n => b n * t^n) v) : ∀ n, a n = b n := by
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) (FormalMultilinearSeries.ofScalars ℝ (a-b)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with t ht
    obtain ⟨v,ha,hb⟩ := ht
    have ht := ha.sub hb
    rw [sub_self] at ht
    have he (n : ℕ) : (FormalMultilinearSeries.ofScalars ℝ (a-b)).coeff n = a n - b n := by
      change (FormalMultilinearSeries.ofScalars ℝ (a-b) n) (fun _ => 1) = _
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      simp
    simpa only [Pi.zero_apply,he,smul_eq_mul,mul_sub,mul_comm] using ht
  intro n
  have hn := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p n (fun _ => 1)) hp.eq_zero
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,sub_eq_zero] using hn

theorem coeff_mul {a b : ℕ → ℝ} {t x y : ℝ}
    (ha : HasSum (fun n => a n * t^n) x) (hb : HasSum (fun n => b n * t^n) y) :
    HasSum (fun n => (∑ k ∈ Finset.range (n+1), a k*b (n-k)) * t^n) (x*y) := by
  have h := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq,hb.tsum_eq] at h
  convert h using 1
  funext n
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mul_mul_mul_comm (a k) (t^k),← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hk))]
#print axioms scalars_unique
#print axioms coeff_mul

end Endpoint

end ADM.Slice
