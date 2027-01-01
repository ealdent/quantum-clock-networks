import SplitKernel

/-! # Adjoint linearization of a local density with a moving weight

The weight is frozen when taking the variational derivative. The
transpose of a finite-order operator is finite order for the same
multiplier, by adjointness of the multiplication maps.
-/
noncomputable section
namespace Wheeler
open TorusSpace Contact
variable {J : Type} [Fintype J]
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000

private theorem transfer (s : R) (p v : Fields J) :
    pairing (fieldMult J s p) v = pairing p (fieldMult J s v) := by
  simp only [pairing_def, fieldMult_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg avg (by ring)

private theorem adjoint_local (s : R) (T : Fields J →ₗ[ℝ] R) (S : R →ₗ[ℝ] Fields J)
    (h : ∀ r v, pairing (S r) v = avg (r * T v))
    (hl : Local (fieldMult J s) (mult s) T) : Local (mult s) (fieldMult J s) S := by
  obtain ⟨n,hn⟩ := hl
  let u := fieldMult J s
  let m := mult s
  have e (k : ℕ) (r : R) (v : Fields J) :
      pairing (((delta m u)^[k] S) r) v =
        (-1:ℝ)^k * avg (r * ((delta u m)^[k] T) v) := by
    induction k generalizing r v with
    | zero => simpa using h r v
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        delta_apply, delta_apply, LinearMap.sub_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, map_sub, LinearMap.sub_apply]
      rw [show ∀ p, pairing (u p) v = pairing p (u v) from fun p => transfer s p v,
        ih, ih]
      simp only [m, mult_apply, mul_sub, map_sub, pow_succ, show ∀ y : R, s*r*y = r*(s*y) from fun y => by ring]
      ring
  change ((delta u m)^[n] T) = 0 at hn
  refine ⟨n, LinearMap.ext fun r => pairing_separates _ fun v => ?_⟩
  change pairing (((delta m u)^[n] S) r) v = 0
  rw [e, hn, LinearMap.zero_apply, mul_zero, map_zero, mul_zero]

namespace Region
variable [DecidableEq J] (B : Region J) (z : B.Config) (a : B.Form)

theorem weighted_euler (r : R) (v : Fields J) :
    pairing (B.mom z (B.constant r * a)) v = avg (r * B.velocity z a v) := by
  rw [← euler, velocity_mul, velocity_const, read_const, zero_mul, zero_add]

def weight : R →ₗ[ℝ] Fields J where
  toFun r := B.mom z (B.constant r * a)
  map_add' r t := by
    apply sub_eq_zero.mp
    apply pairing_separates
    intro v
    rw [map_sub, LinearMap.sub_apply, weighted_euler, map_add, LinearMap.add_apply,
      weighted_euler, weighted_euler, add_mul, map_add, sub_self]
  map_smul' c r := by
    apply sub_eq_zero.mp
    apply pairing_separates
    intro v
    rw [map_sub, LinearMap.sub_apply, weighted_euler, map_smul, LinearMap.smul_apply,
      weighted_euler, smul_mul_assoc, map_smul, RingHom.id_apply, sub_self]

theorem weight_pair (r : R) (v : Fields J) :
    pairing (B.weight z a r) v = avg (r * B.velocity z a v) :=
  B.weighted_euler z a r v

theorem weight_local (s : R) :
    Local (mult s) (fieldMult J s) (B.weight z a) :=
  adjoint_local s _ _ (B.weight_pair z a) (B.velocity_local z a s)

open Density in
theorem weight_formula (r : R) :
    B.weight z a r =
      project B.flip (fun j => atField z.val (adj (B.expr a) (coeff r) j)) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub, LinearMap.sub_apply, weight_pair, pairing_project, velocity,
    LinearMap.comp_apply, tangent_eq]
  exact sub_eq_zero.mpr (adjoint z.val (project B.flip v) (B.expr a) (coeff r))

theorem frozen_hessian (r : R) (v w : Fields J) :
    pairing (B.hess z (B.constant r * a) v) w =
      avg (r * B.velocity z (B.linearChange w a) v) := by
  have e := B.second_var z (B.constant r * a) v w
  have d := ((JetVariation.const r).mul (B.jet z (B.linearChange w a) v)).base.average
  simp only [zero_mul, zero_add, B.read_change] at d
  simp_rw [B.weighted_euler _ a r] at e
  exact e.unique d

#print axioms weight_pair
#print axioms weight_local
#print axioms weight_formula
#print axioms frozen_hessian
end Region
end Wheeler
