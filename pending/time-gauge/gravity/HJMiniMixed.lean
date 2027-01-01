import HJMiniLongitudinal

/-!
# Continuity of a moving covector in the kinetic form

Polarize the kinetic form at each configuration before passing to the limit.
Only the established continuity for fixed test momenta is needed.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem kinetic_affine (z : Q) (v w : Fields J) (u : ℝ) :
    kinetic z (v + u • w) = kinetic z v +
      u * (kinetic z (v+w) - kinetic z v - kinetic z w) + u^2 * kinetic z w := by
  simp only [kinetic, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem kinetic_affine_limit (v w : Fields J) :
    Tendsto (fun u => kinetic (raw v u) (v + u • w)) (𝓝 0) (𝓝 (kinetic background v)) := by
  have ht (p : Fields J) : Tendsto (fun u => kinetic (raw v u) p) (𝓝 0)
      (𝓝 (kinetic background p)) := kinetic_tendsto _ _ _
  have hi : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
  have h := ((ht v).add (hi.mul (((ht (v+w)).sub (ht v)).sub (ht w)))).add
    ((hi.pow 2).mul (ht w))
  simpa only [kinetic_affine, zero_mul, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using h

#print axioms kinetic_affine
#print axioms kinetic_affine_limit

end ADM.Quantum.HJ.Mini
