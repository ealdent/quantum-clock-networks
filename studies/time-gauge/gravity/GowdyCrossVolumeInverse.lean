import GowdyCrossVolumeBranches

/-! # Uniform stability of the two inverse dispersion branches -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real
variable {P C k l : ℝ}

theorem divided_difference (hk : k ≠ 0) (hl : l ≠ 0) :
    reducedEnergy P C k - reducedEnergy P C l = (l-k)*(3/4+C/(k*l)) := by
  unfold reducedEnergy
  field_simp
  ring

theorem stable_on_orientation (hC : 0 ≤ C) (h : 0 < k*l) (P : ℝ) :
    |k-l| ≤ 4/3*|reducedEnergy P C k - reducedEnergy P C l| := by
  obtain ⟨hk,hl⟩ := mul_ne_zero_iff.mp h.ne'
  rw [divided_difference hk hl,abs_mul,abs_sub_comm l k,
    abs_of_nonneg (show 0 ≤ 3/4+C/(k*l) by positivity)]
  nlinarith [mul_nonneg (abs_nonneg (k-l)) (div_nonneg hC h.le)]

theorem root_stability (hC : 0 < C) (P E F : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    |root P C E s - root P C F s| ≤ 4/3 * |E-F| := by
  have hm : 0 < root P C E s * root P C F s := by
    rcases hs with h|h <;> rw [h]
    · exact mul_pos (root_signs hC P E).1 (root_signs hC P F).1
    · exact mul_pos_of_neg_of_neg (root_signs hC P E).2 (root_signs hC P F).2
  have h := stable_on_orientation hC.le hm P
  have he (B : ℝ) (hk : root P C B s ≠ 0) : reducedEnergy P C (root P C B s) = B := by
    apply (roots hC.le hk).mpr
    exact hs.imp (congrArg (root P C B)) (congrArg (root P C B))
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hm.ne'
  rwa [he E h₁,he F h₂] at h

/-- Pointwise norm of the lift of a scalar dispersion branch. -/
theorem jacobian (hC : 0 ≤ C) (P k : ℝ) (hk : k ≠ 0) :
    -deriv (reducedEnergy P C) k = (√(3/4))^2 + (√C/k)^2 := by
  rw [(energy_derivative _ _ hk).deriv,neg_neg,div_pow,sq_sqrt hC,sq_sqrt (by norm_num)]

#print axioms divided_difference
#print axioms stable_on_orientation
#print axioms root_stability
#print axioms jacobian

end ADM.Gowdy.Cross.VolumeForm
