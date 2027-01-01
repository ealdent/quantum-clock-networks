import GravInsertionJet

/-! # Exact Hermite coefficient in a variance finite difference -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 234000
set_option synthInstance.maxSize 2420

variable {f : R}

/-- The variance difference at the zeroth column measures the corresponding even
directional derivative of the insertion, with the exact double factorial. -/
theorem jet_identity (hf : B f f = 1) (r : ℕ) (b : P) :
    C (pairings r) * jetRow f r 0 b = X^(2*r) * poly ((d f ^ (2*r)) b) := by
  induction r generalizing b with
  | zero =>
    rw [jetRow,probeAt_power,pairings,Nat.mul_zero,pow_zero,inv_one,one_smul,
      one_mul,map_one,pow_zero,pow_zero,Module.End.one_apply]
  | succ r ih =>
    have h := jet_step hf r 0 b
    rw [Nat.zero_add] at h
    rw [pairings,map_mul,mul_comm _ (C (pairings r)),mul_assoc,h]
    have e : d f ((d f ^ (2*r+1)) b) = (d f ^ (2*(r+1))) b := by
      rw [Nat.mul_succ,pow_succ' (d f) (2*r+1),Module.End.mul_apply]
    rw [show ∀ a b c x : ℂ[X], a * (X * (b - c * x)) =
            X * (a*b - c*(a*x)) by intros; ring,
        ih,ih,derivative_euler hf,map_add,map_smul,poly_step,e,← C_mul',
        Nat.mul_succ,pow_add]
    ring

/-- Vanishing of a sufficiently high derivative kills the whole row. -/
theorem jet_zero (hf : B f f = 1) {n : ℕ} {b : P} (hb : (d f ^ n) b = 0)
    (r k : ℕ) (hr : n ≤ 2*r) : jetRow f r k b = 0 := by
  induction k generalizing r with
  | zero =>
    have h : (d f ^ (2*r)) b = 0 := by
      rw [← Nat.sub_add_cancel hr,pow_add,Module.End.mul_apply,hb,map_zero]
    apply mul_left_cancel₀ (C_ne_zero.mpr (pairings_ne r))
    rw [jet_identity hf,h,map_zero,mul_zero,mul_zero]
  | succ k ih =>
    have h := ih (r+1) (by omega)
    change jetRow f r (k+1) b - X * jetRow f r k b = 0 at h
    rwa [ih r hr,mul_zero,sub_zero] at h

#print axioms jet_identity
#print axioms jet_zero
end ADM.Quantum.HalfFock.Insertion
