import GowdySingleGeometryRisk

/-! # Exact finite resource ceiling and the construction's spectral limit -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical

theorem weight_ceiling {S : Finset ℕ} {r : ℝ} {w : Balanced}
    (hw : ⟪fixedBasis w,finiteInput S r⟫_ℂ ≠ 0) :
    (weight w.val:ℝ) ≤ (∑ i ∈ S, freq i)*r^2 := by
  have h := finiteInput_support hw
  have hh : w.val.support ⊆ S := by
    intro i hi
    exact Classical.byContradiction (fun h' => Finsupp.mem_support_iff.mp hi ((h i).2.1 h'))
  rw [Occupation.weight,Nat.cast_sum,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (g:=fun i => freq i*r^2) (fun i _ => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => mul_nonneg (freq_pos i).le (sq_nonneg _)))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (h i).2.2 (freq_pos i).le

/-- This is also an upper bound on the actual mean excitation budget.
It applies to the same state used to read the two endpoints. -/
theorem weight_budget (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ y : ℝ, HasSum (fun w : Balanced =>
      ‖⟪fixedBasis w,finiteInput S r⟫_ℂ‖^2 * weight w.val) y ∧
      y ≤ (∑ i ∈ S, freq i)*r^2 := by
  let C := (∑ i ∈ S, freq i)*r^2
  let f (w : Balanced) := ‖⟪fixedBasis w,finiteInput S r⟫_ℂ‖^2
  have h : HasSum (fun w => f w*C) C := by
    simpa only [finiteInput_unit S hr,one_pow,one_mul] using
      (Coordinates.norm_sq fixedBasis (finiteInput S r)).mul_right C
  have hb (w : Balanced) : f w * weight w.val ≤ f w * C := by
    by_cases he : ⟪fixedBasis w,finiteInput S r⟫_ℂ = 0
    · simp only [f,he,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,le_refl]
    exact mul_le_mul_of_nonneg_left (weight_ceiling he) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le
    (fun w => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hb h.summable
  exact ⟨_,hs.hasSum,hasSum_le hb hs.hasSum h⟩

/-- These limits refer to the geometric spectral law on the preparation,
at each fixed reference and ordered interval. -/
theorem finite_geometry {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    (S : Finset ℕ) {δ : ℝ} (hd : 0 < δ) :
    let m := geometricCost (accumulated hs ha ht) S
    Tendsto (fun r => (measurement hs ha ht (finiteInput S r)).real (outsideCost m r δ))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun _ : ℝ => (0:ℝ))
    (h:=fun r : ℝ => 2*(geometricError (accumulated hs ha ht) S / r / δ^2) + 32*S.card/r^2)
    tendsto_const_nhds
  · have hu := (tendsto_const_nhds (x:=geometricError (accumulated hs ha ht) S)).div_atTop
      (tendsto_id (α:=ℝ) (x:=atTop))
    have hv := (tendsto_const_nhds (x:=(32:ℝ)*S.card)).div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa only [zero_div,mul_zero,add_zero] using ((hu.div_const (δ^2)).const_mul 2).add hv
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact finite_geometric_tail hs ha ht S hr hd

#print axioms weight_budget
#print axioms finite_geometry

end ADM.Gowdy.Single
