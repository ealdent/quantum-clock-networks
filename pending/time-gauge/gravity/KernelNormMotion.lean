import KernelNormUniform
import KernelTrace

/-! # A common continuity estimate for the split normal
Translate the spatial integration variable and then transpose the regular
kernel. This leaves the kinetic coefficients fixed, so their translation
modulus never enters the bound.
-/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable (N : R) (z : Q) (p : Poly L)

private theorem reverse_slice (d : Point) (i j : J) :
    translate (-d) (slice z p d i j) = slice z p (-d) j i := by
  apply eval_ext
  intro x
  rw [eval_translate,slice_eval,slice_eval,add_assoc,neg_add_cancel,add_zero]
  exact region.kernel_symmetric z p (x + -d) i x j

theorem reverse_kinetic (d : Point) :
    region.splitKinetic z (kernel N) p d =
      ∑ i, ∑ j, avg (coeff N z i j * slice z p (-d) j i) := by
  simp only [Region.splitKinetic,density,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,avg_move,reverse_slice,mul_comm]

variable {r : ℝ} (hr : 0 < r) {d e : Point}
  (hm : ∀ (g : R) (x : Point),
    (eval (x + -d) g - eval (x + -e) g)^2 ≤ r * traceConstant * mass g)

private theorem row_pos (i j : J) : 0 ≤ avg (rowMass p i j z) :=
  mean_nonneg _ fun x => by rw [rowMass_eval]; exact mass_nonneg _

include hm in
private theorem motion_entry (i j : J) :
    avg (coeff N z i j * (slice z p (-d) j i - slice z p (-e) j i))^2 ≤
      avg ((coeff N z i j)^2) * (r * traceConstant * avg (rowMass p j i z)) := by
  refine (cauchy _ _).trans (mul_le_mul_of_nonneg_left ?_ (avg_sq_nonneg _))
  rw [← smul_eq_mul,← map_smul]
  apply mean_mono
  intro x
  rw [map_pow,map_sub,slice_eval,slice_eval,map_smul,smul_eq_mul,rowMass_eval]
  exact hm _ _

include hr hm in
theorem motion_kinetic :
    (region.splitKinetic z (kernel N) p d - region.splitKinetic z (kernel N) p e)^2 ≤
      r * traceConstant * coeffSize N z * size z p := by
  have hp (i j : J) : 0 ≤ r * traceConstant * avg (rowMass p j i z) :=
    mul_nonneg (mul_nonneg hr.le traceConstant_pos.le) (row_pos z p j i)
  have h := sum_bound
    (fun i => ∑ j, avg (coeff N z i j * (slice z p (-d) j i - slice z p (-e) j i)))
    (fun i => ∑ j, avg ((coeff N z i j)^2))
    (fun i => ∑ j, r * traceConstant * avg (rowMass p j i z))
    (fun _ => Finset.sum_nonneg fun _ _ => avg_sq_nonneg _)
    (fun i => Finset.sum_nonneg fun j _ => hp i j)
    (fun i => sum_bound _ _ _ (fun _ => avg_sq_nonneg _) (hp i) (motion_entry N z p hm i))
  have es : size z p = ∑ i, ∑ j, avg (rowMass p j i z) := Finset.sum_comm
  rw [reverse_kinetic,reverse_kinetic,mul_comm (r * traceConstant),mul_assoc,es]
  simpa only [mul_sub,map_sub,Finset.sum_sub_distrib,coeffSize,Finset.mul_sum] using h

include hr hm in
private theorem motion_real (u : Interaction) (Λ : ℝ) :
    (region.splitH z (kernel N) (potentialDensity u Λ N) p d -
      region.splitH z (kernel N) (potentialDensity u Λ N) p e)^2 ≤
      r * weight u Λ N z * realEnergy z p := by
  rw [Region.splitH,Region.splitH,add_sub_add_right_eq_sub,neg_sub_neg,sub_sq_comm]
  refine (motion_kinetic N z p hr hm).trans ?_
  rw [mul_assoc r traceConstant]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by
    unfold weight
    linarith only [sq_nonneg (potential u Λ N z)]) hr.le)
      (le_add_of_nonneg_left (sq_nonneg _)) (size_nonneg z p)
      (mul_pos hr (weight_pos _ _ _ _)).le

private theorem join_sub (a b c f : ℝ) :
    KernelControl.join a b - KernelControl.join c f = KernelControl.join (a-c) (b-f) := by
  unfold KernelControl.join
  rw [Complex.ofReal_sub,Complex.ofReal_sub,mul_sub]
  abel

include hr hm in
theorem motion_bound (u : Interaction) (Λ : ℝ) (ψ : Wave) :
    ‖splitNormal N z u Λ d ψ - splitNormal N z u Λ e ψ‖^2 ≤
      r * weight u Λ N z * energy z ψ := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  rw [splitNormal,splitNormal,Region.splitOperator_wave,Region.splitOperator_wave,energy_eval,mul_add]
  change ‖KernelControl.join _ _ - KernelControl.join _ _‖^2 ≤ _
  rw [join_sub,norm_join]
  exact add_le_add (motion_real N z a hr hm u Λ) (motion_real N z b hr hm u Λ)

include hr in
/-- The neighborhood of zero is independent of the state, lapse, metric,
interaction, cosmological constant, and base displacement. -/
theorem common_motion :
    ∀ᶠ t : Point in 𝓝 0, ∀ (e : Point) (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (ψ : Wave),
      ‖splitNormal N z u Λ (e-t) ψ - splitNormal N z u Λ e ψ‖^2 ≤
        r * weight u Λ N z * energy z ψ := by
  filter_upwards [uniform_motion (mul_pos hr traceConstant_pos)] with t ht
  intro a v l k y ψ
  apply motion_bound k y hr _ v l ψ
  intro g x
  rw [show x + -(a-t) = x + -a + t by abel]
  exact ht g _

#print axioms reverse_kinetic
#print axioms motion_kinetic
#print axioms common_motion
end ADM.Quantum.KernelTrace
