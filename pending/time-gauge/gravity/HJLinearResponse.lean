import HJPhase
import HJPairHessian
import HJModes
import HJModeGrowth

/-! # The second variation in each spatial mode

At the flat zero-scalar configuration every positive-order correction
is stationary. A mode is specified by a vector v and a covector p
satisfying 2 A p = v and U'' v = k² p. This formulation covers both
the scalar and the transverse traceless gravitational polarization.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Finset Gradient
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 820000

def background := flat 0

theorem correction_succ (c : ℝ) (n : ℕ) :
    correction c (n+1) =
      (2 / (c * wt (n+1))) • (∑ i ∈ antidiagonal n,
        pairAt 1 (correction c i.1) (correction c i.2)) :=
  system.phase_eq c (n+1)

theorem curvature_stationary : momentumAt background (curvature 1) = 0 := by
  rw [curvature, momentumAt_label]
  exact U_mom_flat

theorem stationary (c : ℝ) (n : ℕ) :
    momentumAt background (correction c n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [first_correction, map_smul, curvature_stationary, smul_zero]
    | succ n =>
      rw [correction_succ, map_smul, map_sum]
      apply (smul_eq_zero_of_right _)
      refine sum_eq_zero fun i hi => ?_
      have he := mem_antidiagonal.mp hi
      exact momentumAt_pair_zero _ _ _ _ (ih _ (by omega)) (ih _ (by omega))

structure Mode (k : ℕ) where
  v : Fields J
  p : Fields J
  nonzero : v ≠ 0
  kinetic : (kernel 1).A background p = (1/2:ℝ) • v
  curvature_test : hessianAt background (curvature 1) v = ((k:ℝ)^2) • p

def scalarMode (k : ℕ) (hk : 0 < k) : Mode k where
  v := pack (0,mode k)
  p := pack (0,mode k)
  nonzero := mode_pack_ne_zero hk
  kinetic := kernel_flat_scalar _
  curvature_test := by rw [curvature, hessianAt_label]; exact U_hess_mode k

namespace Mode
variable {k : ℕ} (m : Mode k)

theorem covector_ne : m.p ≠ 0 := by
  intro h
  have he := m.kinetic
  rw [h, map_zero] at he
  exact m.nonzero ((smul_eq_zero.mp he.symm).resolve_left (by norm_num))

theorem product (a b : Integrated) (α β : ℝ)
    (ha : momentumAt background a = 0) (hb : momentumAt background b = 0)
    (ea : hessianAt background a m.v = α • m.p)
    (eb : hessianAt background b m.v = β • m.p) :
    hessianAt background (pairAt 1 a b) m.v = (α*β) • m.p := by
  rw [hessianAt_pair 1 background a b ha hb]
  simp only [ea, eb, map_smul, m.kinetic, smul_smul, ← add_smul]
  congr 1
  ring

theorem eigenvalue (c : ℝ) (hc : c ≠ 0) (n : ℕ) :
    hessianAt background (correction c n) m.v = modeCoeff c k n • m.p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [first_correction, map_smul, LinearMap.smul_apply, m.curvature_test,
        smul_smul, modeCoeff_zero]
      congr 1
      ring
    | succ n =>
      rw [correction_succ, map_smul, LinearMap.smul_apply, map_sum,
        LinearMap.sum_apply, modeCoeff_succ c k hc, ← smul_smul, Finset.sum_smul]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have he := mem_antidiagonal.mp hi
      exact m.product _ _ _ _ (stationary _ _) (stationary _ _) (ih _ (by omega))
        (ih _ (by omega))

end Mode

#print axioms stationary
#print axioms scalarMode
#print axioms Mode.covector_ne
#print axioms Mode.product
#print axioms Mode.eigenvalue
end ADM.Quantum.HJ
