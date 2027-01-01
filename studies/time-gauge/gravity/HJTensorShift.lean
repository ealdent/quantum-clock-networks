import HJTensor

/-!
# Distinct gravitational polarizations modulo spatial shifts

The curvature of the origin is zero, so its Lie derivative vanishes.
The full potential Hessian therefore annihilates every infinitesimal
spatial gauge direction there. This separates the two transverse modes
even after arbitrary shifts have been added.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem U_hess_shift (X : Vec R) :
    region.hess (flat 0) (U 1) ((tangent X).X (flat 0)) = 0 := by
  have h₀ : chart.dir X 0 = 0 := by simp [Electric.Chart.dir]
  have hl : lie chart X 0 = 0 := by
    funext i j
    simp [lie]
  have he : lie chart X (g (flat 0)).q = (g (flat 0)).shiftT X := by
    rw [Metric.shiftT, origin_inverse, delta_both]
  rw [tangent_X, Symbol.v, flat_phi, h₀, he]
  apply pairing_separates
  intro w
  rw [U_hess_metric_test ((g (flat 0)).shiftT_sym X), Metric.ricci_rate, origin_ricci, hl,
    pair_zero, map_zero]

theorem polarizedMode_not_shift {k : ℕ} (hk : 0 < k) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (X : Vec R) : polarizedMode k a b ≠ (tangent X).X (flat 0) := by
  intro e
  have hc := U_hess_polarized k a b
  rw [e, U_hess_shift, ← e] at hc
  exact (smul_ne_zero (by positivity : (k : ℝ)^2 / 2 ≠ 0) (polarizedMode_ne_zero hk h)) hc.symm

theorem polarizedMode_mod_shift {k : ℕ} (hk : 0 < k) {a b c d : ℝ} (X : Vec R)
    (h : polarizedMode k a b - polarizedMode k c d = (tangent X).X (flat 0)) :
    a = c ∧ b = d := by
  have e := congrArg (region.hess (flat 0) (U 1)) h
  rw [map_sub, U_hess_polarized, U_hess_polarized, U_hess_shift, sub_eq_zero] at e
  have he : polarizedMode k a b = polarizedMode k c d :=
    smul_right_injective _ (by positivity : (k : ℝ)^2 / 2 ≠ 0) e
  have ab : (a,b) = (c,d) := polarizedMode_injective hk he
  exact Prod.mk.inj ab

#print axioms U_hess_shift
#print axioms polarizedMode_not_shift
#print axioms polarizedMode_mod_shift
end ADM.Quantum.HJ
