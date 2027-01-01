import HalfMomentsStep
import ADMTorus

/-!
# An exact radial identity for half-density moments

At a nonvanishing F the half-density Lie derivative can realize
one half of any coordinate derivative divided by F. This avoids
a continuity assumption when passing to an arbitrary test function.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1100000

variable {ℓ : P →ₗ[ℂ] ℂ}

/-- The Lie derivative of the product F² is a divergence. -/
theorem transport_inverse (F r : R) (hr : F*r = 1) (i : I) (a : R) :
    transport (coord i (a * (r*r))) F = (1/2:ℝ) • (chart.d i a * r) := by
  rw [coord_transport]
  apply eval_ext
  intro x
  have he := congrArg (eval x) hr
  have hd := congrArg (fun b => eval x (chart.d i b)) hr
  rw [map_mul,map_one] at he
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,Derivation.map_one_eq_zero,
    map_zero] at hd
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,map_smul]
  linear_combination eval x a * eval x r * hd + (eval x (chart.d i a) * eval x r / 2) * he

theorem Invariant.tangent (H : Invariant ℓ) (F : R) (m : ℕ) (X : Vec R) :
    probe ℓ (field F ^ m) (transport X F) = 0 := by
  have he := H X (field F ^ (m+1))
  rw [power _ (D_mul X),D_field,smul_mul_assoc,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at he
  have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).resolve_left Complex.I_ne_zero

theorem Invariant.radial (H : Invariant ℓ) (F r : R) (hr : F*r = 1)
    (m : ℕ) (G : R) : ℓ (field G * field F ^ m) =
      (avg (G*F) : ℂ) * ℓ (field r * field F ^ m) := by
  let L : R →ₗ[ℝ] ℂ := (probe ℓ (field F ^ m)).comp (LinearMap.mulRight ℝ r)
  have hz (i : I) (a : R) : L (chart.d i a) = 0 := by
    have he := H.tangent F m (coord i (a*(r*r)))
    rw [transport_inverse F r hr,map_smul,smul_eq_zero] at he
    exact he.resolve_left (by norm_num)
  have e := DensityCov.average_unique L hz (G*F)
  change probe ℓ _ (G*F*r) = _ • probe ℓ _ (1*r) at e
  rw [mul_assoc,hr,mul_one,one_mul,Complex.real_smul] at e
  exact e

private theorem mean_cos : avg (cs 0) = 0 := by
  have h := stokes 0 (sn 0)
  rwa [d_sn,if_pos rfl] at h

/-- Test the radial identity along the ray t + cos(x), t > 1. -/
theorem Invariant.ray (H : Invariant ℓ) (m : ℕ) {t : ℝ} (ht : 1 < t) :
    ℓ (field 1 * ((t:ℂ) • field 1 + field (cs 0)) ^ m) =
      (2 * (t:ℂ)) * ℓ (field (cs 0) * ((t:ℂ) • field 1 + field (cs 0)) ^ m) := by
  let F : R := t • (1 : R) + cs 0
  have hi (x : Point) : eval x F ≠ 0 := by
    simp only [F,map_add,map_smul,map_one,smul_eq_mul,mul_one,cs_eval]
    exact ne_of_gt (by linarith [Real.neg_one_le_cos (x 0)])
  let r := reciprocal F hi
  have hr : F*r = 1 := mul_reciprocal F hi
  have h1 : avg (1 * F) = t := by
    rw [one_mul,show F = t • (1:R) + cs 0 from rfl,map_add,map_smul,avg_one,
      mean_cos,smul_eq_mul,mul_one,add_zero]
  have hc : avg (cs 0 * F) = 1/2 := by
    rw [show F = t • (1:R) + cs 0 from rfl,mul_add,mul_smul_comm,mul_one,map_add,
      map_smul,mean_cos,smul_zero,zero_add,← sq]
    exact ADM.Torus.avg_sq
  have he : field F = (t:ℂ) • field 1 + field (cs 0) := by simp only [F,field_add,field_smul]
  rw [← he,H.radial F r hr m 1,H.radial F r hr m (cs 0),h1,hc]
  push_cast
  ring

#print axioms transport_inverse
#print axioms Invariant.tangent
#print axioms Invariant.radial
#print axioms Invariant.ray
end ADM.Quantum.HalfFock.Moments
