import SliceEndpointSeries
import SliceEndpointComparison

/-! # A finite Taylor bound at the first characteristic point -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint



def lossCoeff (a b : ℝ) (n : ℕ) : ℝ := (if n = 0 then 1 else 0) - d a b n

theorem loss_nn {a b : ℝ} (hb : 0 < b) (ha : b < a) (n : ℕ) :
    0 ≤ lossCoeff a b n := by
  cases n with
  | zero => simp [lossCoeff,d]
  | succ n => simpa [lossCoeff] using d_nonpos hb.le ha.le n

theorem root_partial {a b t : ℝ} (hb : 0 < b) (ha : b < a) (ht : 0 ≤ t)
    (ht' : t*a < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, lossCoeff a b n * t^n ≤ 1 - Real.sqrt (q a b t) := by
  have h₁ : HasSum (fun n : ℕ => (if n = 0 then (1:ℝ) else 0)*t^n) 1 := by
    refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [hn]
  have hd := d_sum hb ha (show |t| * a < 1 by rwa [abs_of_nonneg ht])
  have hh : HasSum (fun n => lossCoeff a b n * t^n) (1-Real.sqrt (q a b t)) := by
    simpa only [lossCoeff,sub_mul] using h₁.sub hd
  rw [← hh.tsum_eq]
  exact hh.summable.sum_le_tsum _ (fun n _ => mul_nonneg (loss_nn hb ha n) (pow_nonneg ht _))

theorem root_edge {a b R : ℝ} (hb : 0 < b) (ha : b < a) (hr : 0 < R)
    (hr' : R*a ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, lossCoeff a b n * R^n ≤ 1 - Real.sqrt (q a b R) := by
  let f (x : ℝ) := ∑ n ∈ Finset.range N, lossCoeff a b n * x^n
  let j (x : ℝ) := 1 - Real.sqrt (q a b x)
  have hf : Continuous f := by unfold f; fun_prop
  have hj : Continuous j := by unfold j q; fun_prop
  refine le_of_tendsto_of_tendsto (hf.continuousWithinAt (s:=Iio R) (x:=R))
    (hj.continuousWithinAt (s:=Iio R) (x:=R)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with t ht ht'
  exact root_partial hb ha (le_of_lt ht')
    ((mul_lt_mul_of_pos_right ht (hb.trans ha)).trans_le hr') N
#print axioms loss_nn
#print axioms root_partial
#print axioms root_edge

end Endpoint

end ADM.Slice
