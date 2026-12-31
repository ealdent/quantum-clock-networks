import SliceBinaryNarrowAverage

/-! # Uniform high-carrier approximation on a relatively narrow band -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open Gowdy.Weyl (fourier phase phase_add phase_cont phase_zero phase_norm)
open GroupLaw (energy)
open scoped Topology InnerProductSpace InnerProduct ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {B w t C : ℝ} {x : Space} {ψ v a d : H}

/-- Reflection across the selected half-line is a contraction. -/
private theorem reflection (v : H) : ‖P v + P v - v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (P v + P v) v,Lp.coeFn_add (P v) (P v),gate.acts v]
    with r hs ha hp
  rw [hs,Pi.sub_apply,ha,Pi.add_apply,hp]
  by_cases h : r ∈ Iic (0:ℝ) <;> simp [h]

/-- The factor 1/2 comes from projecting the reflected leakage, since the
leakage itself is orthogonal to the entire positive-frequency subspace. -/
theorem defect_le_leak (x : Space) : 2 * ‖(Q - Q*Q) x‖ ≤ ‖leak embed P x‖ := by
  let z := leak embed P x
  have h0 : Fold.project z = 0 := by
    change embed ((embed.toContinuousLinearMap†) (leak embed P x)) = 0
    rw [leak_orthogonal,map_zero]
  have he : Fold.project (P z) = embed ((Q-Q*Q) x) := by
    change embed ((embed.toContinuousLinearMap†) (P (P (embed x) - embed (Q x)))) = _
    rw [map_sub,← ContinuousLinearMap.mul_apply,gate.idem,map_sub,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
    rfl
  have hm := (Fold.project_norm (P z + P z - z)).trans (reflection z)
  rw [map_sub,map_add,h0,sub_zero,he,← two_smul ℝ,norm_smul,Real.norm_ofNat,
    embed.norm_map] at hm
  exact hm

/-- The full rejected component is small uniformly over the spectral window. -/
theorem narrow_leak_sqrt (hB : 0 < B) (hw : 0 ≤ w) (hx : ‖x‖ = 1)
    (hp : Supported (Icc B (B+w)) (fourier (embed x))) :
    ‖leak embed P x‖ ≤ 2*Real.sqrt (2*(w/B)) := by
  change ‖P (embed x) - Fold.project (P (embed x))‖ ≤ _
  apply reject_average hB
  intro t ht
  rw [← Real.sqrt_sq (norm_nonneg (_ - _))]
  apply Real.sqrt_le_sqrt
  refine (cut_increment B ht.1.le (show ‖embed x‖ = 1 by rw [embed.norm_map,hx])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (band_modulus hx hp ht.1.le).trans ?_
  rw [div_eq_mul_inv,mul_comm w]
  exact mul_le_mul_of_nonneg_right ht.2 hw

theorem narrow_sqrt (hB : 0 < B) (hw : 0 ≤ w) (hx : ‖x‖ = 1)
    (hp : Supported (Icc B (B+w)) (fourier (embed x))) :
    ‖(Q-Q*Q) x‖ ≤ Real.sqrt (2*(w/B)) :=
  le_of_mul_le_mul_left ((defect_le_leak x).trans (narrow_leak_sqrt hB hw hx hp)) (by norm_num)

theorem narrow_leak (hB : 0 < B) (hw : 0 ≤ w) (hx : ‖x‖ = 1)
    (hp : Supported (Icc B (B+w)) (fourier (embed x))) :
    ‖leak embed P x‖ ≤ 2*(w/B + Real.sqrt (2*(w/B))) := by
  refine (narrow_leak_sqrt hB hw hx hp).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

theorem narrow (hB : 0 < B) (hw : 0 ≤ w) (hx : ‖x‖ = 1)
    (hp : Supported (Icc B (B+w)) (fourier (embed x))) :
    ‖(Q-Q*Q) x‖ ≤ 2*(w/B + Real.sqrt (2*(w/B))) := by
  refine (narrow_sqrt hB hw hx hp).trans ?_
  linarith only [div_nonneg hw hB.le,Real.sqrt_nonneg (2*(w/B))]

#print axioms defect_le_leak
#print axioms narrow_sqrt
#print axioms narrow
#print axioms narrow_leak
end ADM.Slice.BinaryCell
