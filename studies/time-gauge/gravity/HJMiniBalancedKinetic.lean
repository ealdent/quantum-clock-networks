import HJMiniBalanced
import HJMiniMixed

/-!
# The longitudinal correction preserves the leading kinetic coefficient
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 950000

def balancedADM (Λ α P : ℝ) (k : ℕ) (b d u p : ℝ) : ℝ :=
  classicalADM Λ (point α (polarizedMode k b d) u) (balancedMomentum α P k b d u p)

theorem balancedADM_eq (Λ α P : ℝ) (k : ℕ) (b d u p : ℝ) :
    let z := point α (polarizedMode k b d) u
    balancedADM Λ α P k b d u p = baseEnergy Λ α P +
      (p^2 * kinetic z (balancedShape α k b d u) + (curvature 1).val z) := by
  have h : pairing (p • balancedShape α k b d u)
      (scaleVector (point α (polarizedMode k b d) u)) = 0 := by
    rw [map_smul, LinearMap.smul_apply, balanced_scale, smul_zero]
  dsimp only
  rw [balancedADM, balancedMomentum, exact_split Λ α P _ _ (point_volume _ _ _) h, kinetic_smul]

theorem balancedADM_zero (Λ α P : ℝ) (k : ℕ) (b d : ℝ) :
    balancedADM Λ α P k b d 0 0 = baseEnergy Λ α P := by
  rw [balancedADM_eq, point_zero, curvature_critical_value (scaledOrigin_critical _)]
  simp

variable (α : ℝ) (k : ℕ) (b d : ℝ)

theorem balanced_covector_kinetic (u : ℝ) :
    let v := polarizedMode k b d
    kinetic (point α v u) (balancedCovector α k b d u) =
      Real.exp (-(3/2) * factor α v u) * kinetic (raw v u) (v + u • longitudinal k) := by
  have hs : project region.flip (polarizedMode k b d + u • longitudinal k) =
      polarizedMode k b d + u • longitudinal k := by
    have hp : project region.flip (polarizedMode k b d) = polarizedMode k b d :=
      project_pack _ (polarization_sym k b d)
    rw [map_add, map_smul, hp, longitudinal_projected]
  have hp : (polarizedMode k b d + u • longitudinal k) none = 0 := by
    change (0 : R) + u • (0 : R) = 0
    rw [smul_zero, add_zero]
  dsimp only [balancedCovector]
  rw [kinetic_smul, point, kinetic_rescale _ _ hs hp, ← mul_assoc,
    pow_two, ← Real.exp_add, ← Real.exp_add]
  ring_nf

variable (hk : 0 < k) (hu : b^2+d^2 = 1)
include hk hu

theorem balanced_kinetic :
    let v := polarizedMode k b d
    ∀ᶠ u : ℝ in 𝓝 0, kinetic (point α v u) (balancedShape α k b d u) =
      ((jac v u)⁻¹)^2 * (Real.exp (-(3/2) * factor α v u) *
        kinetic (raw v u) (v + u • longitudinal k) + u^2 / (6 * (Real.exp α)^3)) := by
  dsimp only
  filter_upwards [balanced_dilation α k b d hk hu] with u he
  dsimp only [balancedShape]
  rw [kinetic_smul, horizontal_kinetic, balanced_covector_kinetic, scaleVector,
    map_smul, he, smul_eq_mul, point_volume]
  ring

theorem balanced_kinetic_limit :
    Tendsto (fun u => kinetic (point α (polarizedMode k b d) u) (balancedShape α k b d u))
      (𝓝 0) (𝓝 (((Real.exp α)^3)⁻¹)) := by
  let v := polarizedMode k b d
  have he := ((factor_limit α v).const_mul (-(3/2) : ℝ)).rexp
  have hk' := kinetic_affine_limit v (longitudinal k)
  have hf : kinetic background v = 1 := by
    have h : (kernel 1).A background v = v := kernel_polarizedMode k b d
    rw [kinetic, h]
    exact (polarized_unit k b d hk hu).norm
  have hd : Tendsto (fun u : ℝ => u^2 / (6 * (Real.exp α)^3)) (𝓝 0) (𝓝 0) := by
    simpa using (((continuous_id.pow 2).div_const (6 * (Real.exp α)^3)).tendsto (0 : ℝ))
  have h := (((jac_limit v).inv₀ one_ne_zero).pow 2).mul ((he.mul hk').add hd)
  have e : Real.exp (-(3/2) * (2*α)) = ((Real.exp α)^3)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    push_cast
    ring_nf
  rw [inv_one, one_pow, one_mul, add_zero, e, hf, mul_one] at h
  exact h.congr' ((balanced_kinetic α k b d hk hu).mono fun _ h₁ => h₁.symm)

#print axioms balancedADM_eq
#print axioms balancedADM_zero
#print axioms balanced_covector_kinetic
#print axioms balanced_kinetic
#print axioms balanced_kinetic_limit

end ADM.Quantum.HJ.Mini
