import SliceFluxSeries

/-! # Every smooth scalar test commutes with the graph sum -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {a : Index → ℝ}

theorem remainder (T : R) (h : Rapid a) (V : Finset Index) (x : Point) :
    |eval x ((∑ i ∈ V, a i • osc T i) - series T h)| ≤
      (∑' i, |a i|) - ∑ i ∈ V, |a i| := by
  have u := (series_at T h x).add h.absolute.hasSum
  have v := h.absolute.hasSum.sub (series_at T h x)
  have hu := u.summable.sum_le_tsum V (fun i _ =>
    neg_le_iff_add_nonneg.mp (abs_le.mp (osc_bound T i (a i) x)).1)
  have hv := v.summable.sum_le_tsum V (fun i _ =>
    sub_nonneg.mpr (abs_le.mp (osc_bound T i (a i) x)).2)
  rw [u.tsum_eq,Finset.sum_add_distrib] at hu
  rw [v.tsum_eq,Finset.sum_sub_distrib] at hv
  rw [map_sub,map_sum]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem series_test (T : R) (h : Rapid a) (g : R) :
    HasSum (fun i => avg (g * (a i • osc T i))) (avg (g * series T h)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e := (tendsto_const_nhds (x := ∑' i, |a i|) |>.sub h.absolute.hasSum).mul_const
    (avg (1+g^2))
  rw [sub_self,zero_mul] at e
  refine squeeze_zero (fun V => norm_nonneg _) (fun V => ?_) e
  have u := LatticeExact.test_bound g _ (remainder T h V)
  rw [mul_sub,Finset.mul_sum,map_sub,map_sum] at u
  exact u

theorem Rapid.bound (h : Rapid a) {b : Index → ℝ} {c : ℝ}
    (hb : ∀ i, |b i| ≤ c) : Rapid (fun i => a i * b i) := by
  intro n
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (ν_pos i).le _)
    (abs_nonneg _)) (fun i => ?_) ((h n).mul_right c)
  dsimp only
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i)
    (mul_nonneg (pow_nonneg (ν_pos i).le _) (abs_nonneg _))

#print axioms remainder
#print axioms series_test
#print axioms Rapid.bound

end ADM.Slice.GraphFlux
