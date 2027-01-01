import GowdyVolumeUVAmpStrong

/-! # Exact occupation moments on the infinite ladder

The normalized state is in the number-operator domain. Its mean and
second moment follow by shifting the geometric probabilities once. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

namespace Pair
variable {w a : ℝ} (p : Pair w a)

theorem state_hasSum_sq (b : ℝ) : HasSum (fun j : ℕ => ‖p.state b j‖^2) 1 := by
  simpa only [p.state_apply] using p.amp_hasSum b

private theorem shift_sq (b : ℝ) (j : ℕ) :
    ‖p.u b‖^2 * ‖p.state b (j+1)‖^2 = ‖p.v b‖^2 * ‖p.state b j‖^2 := by
  have he : p.u b * p.state b (j+1) = p.v b * p.state b j := by
    rw [p.state_apply,p.state_apply,amp,amp,pow_succ]
    have hq : p.u b * p.ratio b = p.v b := mul_div_cancel₀ _ (p.un b)
    rw [show p.u b * (p.vac b * (p.ratio b ^ j * p.ratio b)) =
      (p.u b * p.ratio b) * (p.vac b * p.ratio b ^ j) by ring,hq]
  rw [← mul_pow,← mul_pow,← norm_mul,← norm_mul,he]

private theorem moment (b : ℝ) {f : ℕ → ℝ} {d : ℝ} (h : Summable f) (h₀ : f 0 = 0)
    (hs : HasSum (fun j => ‖p.u b‖^2 * f (j+1)) (‖p.v b‖^2 * ((∑' j, f j) + d))) :
    HasSum f (‖p.v b‖^2 * d) := by
  have ht : HasSum (fun j => f (j+1)) (∑' j, f j) := by
    rw [hasSum_nat_add_iff]
    simpa only [Finset.range_one,Finset.sum_singleton,h₀,add_zero] using h.hasSum
  have he := (ht.mul_left (‖p.u b‖^2)).unique hs
  rw [show ‖p.u b‖^2 = ‖p.v b‖^2 + 1 by linarith only [p.det b]] at he
  have hz : ∑' j, f j = ‖p.v b‖^2 * d := by linarith only [he]
  exact hz ▸ h.hasSum

theorem occupation_hasSum (b : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ) * ‖p.state b j‖^2) (‖p.v b‖^2) := by
  have h : Summable (fun j : ℕ => (j:ℝ) * ‖p.state b j‖^2) := by
    simpa only [p.state_apply,pow_one] using p.amp_moment b 1
  rw [← mul_one (‖p.v b‖^2)]
  apply moment p b h (by simp)
  refine ((h.hasSum.add (p.state_hasSum_sq b)).mul_left (‖p.v b‖^2)).congr_fun ?_
  intro j
  rw [Nat.cast_add,Nat.cast_one,mul_left_comm (‖p.u b‖^2),p.shift_sq]
  ring

theorem occupation_sq_hasSum (b : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ)^2 * ‖p.state b j‖^2)
      (‖p.v b‖^2 * (2*‖p.v b‖^2 + 1)) := by
  have h := p.number_domain b
  apply moment p b h (by simp)
  refine ((h.hasSum.add (((p.occupation_hasSum b).mul_left 2).add
    (p.state_hasSum_sq b))).mul_left (‖p.v b‖^2)).congr_fun ?_
  intro j
  rw [Nat.cast_add,Nat.cast_one,mul_left_comm (‖p.u b‖^2),p.shift_sq]
  ring

theorem number_mean (b : ℝ) :
    ⟪p.state b,p.number b⟫_ℂ = ((‖p.v b‖^2 : ℝ) : ℂ) := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (p.state b) (p.number b)).unique ?_
  refine ((p.occupation_hasSum b).mapL Complex.ofRealCLM).congr_fun ?_
  intro j
  rw [p.number_apply,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  change _ = ((↑j * ‖p.state b j‖^2 : ℝ) : ℂ)
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  rfl

theorem number_second (b : ℝ) :
    ‖p.number b‖^2 = ‖p.v b‖^2 * (2*‖p.v b‖^2 + 1) :=
  (p.norm_number_sq b).trans (p.occupation_sq_hasSum b).tsum_eq

theorem number_variance (b : ℝ) :
    ‖p.number b‖^2 - ‖⟪p.state b,p.number b⟫_ℂ‖^2 = ‖p.v b‖^2 * (1 + ‖p.v b‖^2) := by
  rw [p.number_second,p.number_mean,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  ring

end Pair

#print axioms Pair.state_hasSum_sq
#print axioms Pair.occupation_hasSum
#print axioms Pair.occupation_sq_hasSum
#print axioms Pair.number_mean
#print axioms Pair.number_second
#print axioms Pair.number_variance

end ADM.Gowdy.VolumeUV
