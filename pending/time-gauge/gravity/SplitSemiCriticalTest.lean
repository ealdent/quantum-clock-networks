import SplitSemiCriticalPair

/-! # Exact order-twenty-two response and its physical normalization -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat Three
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem outer_linear (K U Y : End) (x y z w : ℂ)
    (h : part 22 (Repeat.act U Y) = 0) :
    part 22 (w • Repeat.act (x • K + y • U) (z • Y)) =
      (w * (x * z)) • part 22 (Repeat.act (K + U) Y) := by
  rw [← partMap_apply] at h
  simp only [← partMap_apply, Three.act_add, Three.act_scalar, map_add, map_smul, h,
    smul_zero, add_zero, smul_smul]
  rw [mul_assoc, mul_comm z x]

attribute [local irreducible] kinetic potential

/-- The divided trace coefficient scales on the entire algebraic domain. -/
theorem critical_operator (j : ℕ) (d : ℝ) (hd : d ≠ 0) :
    part 22 (criticalTree j d normalTree) = (d : ℂ)^24 • part 22 (threeNormal j) := by
  have h : criticalTree j d (.fork (C 1) (C c)) = (d : ℂ)^16 • innerPair j :=
    criticalTree_pair j d hd 1 c
  rw [normalTree, criticalTree_fork, h, criticalTree_normal,
    outer_linear _ _ _ _ _ _ _ (outer_potential_vanish j),
    threeNormal, normal_split j c]
  have hz := Complex.ofReal_ne_zero.mpr hd
  rw [← pow_add, show (10 : ℕ) + 16 = 2 + 24 by decide,
    pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hz)]

theorem critical_value (j : ℕ) (d : ℝ) (hd : d ≠ 0) :
    vacuum (part 22 (tree (fun _ : Unit => d^2)
      (fun _ => displaced (Fock (W.index j)) 0 d) normalTree ())) =
      -((d : ℂ)^24 * (Three.scale j : ℂ)) := by
  rw [← criticalTree, critical_operator j d hd, map_smul, normal_coefficient,
    smul_eq_mul, mul_neg]

/-- Change the trace parameter from unscaled coordinates to physical coordinates. -/
def critical (j : ℕ) (d : ℝ) : ℂ :=
  (d : ℂ)⁻¹ ^ 22 * vacuum (part 22 (criticalTree j d normalTree))

theorem critical_eq (j : ℕ) (d : ℝ) (hd : d ≠ 0) :
    critical j d = (-(d^2 * Three.scale j) : ℝ) := by
  have hz := Complex.ofReal_ne_zero.mpr hd
  rw [critical, criticalTree, critical_value j d hd, mul_neg, ← mul_assoc, inv_pow,
    show (24 : ℕ) = 22 + 2 by decide, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
  push_cast
  rfl

#print axioms critical_operator
#print axioms critical_value
#print axioms critical
#print axioms critical_eq

end ADM.Split.Semi
