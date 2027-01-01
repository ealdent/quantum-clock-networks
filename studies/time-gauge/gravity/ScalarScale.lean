import ScalarScaleKinetic
import Mathlib.Tactic.Module

/-! # Two independent weights of the half-lapse ADM kinetic term -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem rho_seed (s : ℝ) : rho s seed = seed := by
  apply Subtype.ext
  funext z
  rw [rho_eval,seed_apply,seed_apply]

theorem rho_mult (s : ℝ) (a : L) :
    rho s * mult a = mult (scalarLabel s a) * rho s := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  rw [Module.End.mul_apply,Module.End.mul_apply,rho_eval,mult_apply,mult_apply,
    scalarLabel_value,rho_eval]

theorem rho_kinetic (s : ℝ) (r : R) :
    rho s * kinetic r = ex (-2*s) • kinetic r * rho s := by
  apply LinearMap.ext
  intro p
  have h := (rule_scalar s r).wave rfl p
  rw [Complex.ofReal_zero,zero_smul,zero_add] at h
  exact h

theorem rho_halfK (s : ℝ) (r : R) :
    rho s * Half.halfK r =
      Half.halfK r * rho s + (ex (-2*s)-1) • kinetic r * rho s := by
  apply LinearMap.ext
  intro p
  have h := (rule_half s r).wave rfl p
  rw [Complex.ofReal_one,one_smul,Complex.ofReal_sub,Complex.ofReal_one] at h
  exact h

theorem rho_gravity (s : ℝ) (r : R) : rho s * gravity r = gravity r * rho s := by
  apply LinearMap.ext
  intro p
  have hk : rho s (kinetic r p) = ex (-2*s) • kinetic r (rho s p) :=
    LinearMap.congr_fun (rho_kinetic s r) p
  have hh : rho s (Half.halfK r p) =
      Half.halfK r (rho s p) + (ex (-2*s)-1) • kinetic r (rho s p) :=
    LinearMap.congr_fun (rho_halfK s r) p
  change rho s (Half.halfK r p - kinetic r p) =
    Half.halfK r (rho s p) - kinetic r (rho s p)
  rw [map_sub,hk,hh]
  module

#print axioms rho_seed
#print axioms rho_mult
#print axioms rho_kinetic
#print axioms rho_halfK
#print axioms rho_gravity

end ADM.Quantum.Response.Order
