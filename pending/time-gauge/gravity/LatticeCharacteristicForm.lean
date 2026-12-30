import LatticeChartFlowNoether

/-! # Minus the exterior derivative of the reduced one-form

The coefficient of log scale may depend explicitly on that coordinate.
All derivatives below are on the full finite input space.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site}

/-- The TT Liouville term, bilinear in the base point and test vector. -/
def ttLiouville (S : Finset Site) : Input S →ₗ[ℝ] Input S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun d v : Input S => ∑ i : ↥S, ∑ b : Fin 2, d.2.2 i b * v.2.1 i b)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, Finset.mul_sum, -Fin.sum_univ_two])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm, Finset.mul_sum, -Fin.sum_univ_two])

/-- The log-scale one-form after removal of the volume term. -/
def reducedOneForm (κ : ℝ) (H : Input S → ℝ) (d v : Input S) : ℝ :=
  ttLiouville S d v - κ * H d * v.1

/-- At fixed input the one-form is a continuous linear covector. -/
theorem reducedOneForm_covector (κ : ℝ) (H : Input S → ℝ) (d : Input S) :
    reducedOneForm κ H d = ⇑((ttLiouville S d).toContinuousLinearMap -
      (κ * H d) • ContinuousLinearMap.fst ℝ ℝ (Coord S × Coord S)) := rfl

/-- Evaluate minus the exterior derivative on constant vector fields. -/
def minusExterior (θ : Input S → Input S → ℝ) (d v w : Input S) : ℝ :=
  fderiv ℝ (fun y => θ y v) d w - fderiv ℝ (fun y => θ y w) d v

variable {H : Input S → ℝ} {d : Input S}

theorem reducedOneForm_hasFDerivAt (κ : ℝ) (hH : DifferentiableAt ℝ H d) (v : Input S) :
    HasFDerivAt (fun y => reducedOneForm κ H y v)
      (((ttLiouville S).flip v).toContinuousLinearMap - v.1 • (κ • fderiv ℝ H d)) d :=
  ((ttLiouville S).flip v).toContinuousLinearMap.hasFDerivAt.sub
    ((hH.hasFDerivAt.const_mul κ).mul_const v.1)

/-- The skew form on the extended input space, including the clock. -/
def reducedOmega (κ : ℝ) (H : Input S → ℝ) (d : Input S) :
    Input S →ₗ[ℝ] Input S →ₗ[ℝ] ℝ :=
  let A := (fderiv ℝ H d).toLinearMap.smulRight (LinearMap.fst ℝ ℝ (Coord S × Coord S))
  (ttLiouville S).flip - ttLiouville S + κ • (A - A.flip)

theorem minusExterior_reduced (κ : ℝ) (hH : DifferentiableAt ℝ H d) (v w : Input S) :
    minusExterior (reducedOneForm κ H) d v w = reducedOmega κ H d v w := by
  rw [minusExterior, (reducedOneForm_hasFDerivAt κ hH v).fderiv,
    (reducedOneForm_hasFDerivAt κ hH w).fderiv]
  simp [reducedOmega]
  ring

theorem reducedOmega_apply (κ : ℝ) (H : Input S → ℝ) (d v w : Input S) :
    reducedOmega κ H d v w =
      (∑ i : ↥S, ∑ b : Fin 2, (v.2.1 i b * w.2.2 i b - v.2.2 i b * w.2.1 i b)) +
      κ * (fderiv ℝ H d v * w.1 - fderiv ℝ H d w * v.1) := by
  simp [reducedOmega, ttLiouville, Finset.sum_sub_distrib, mul_comm]

theorem reducedOmega_skew (κ : ℝ) (H : Input S → ℝ) (d v w : Input S) :
    reducedOmega κ H d v w = -reducedOmega κ H d w v := by
  simp [reducedOmega]
  ring

theorem reducedOmega_self (κ : ℝ) (H : Input S → ℝ) (d v : Input S) :
    reducedOmega κ H d v v = 0 := by simp [reducedOmega]

/-- The autonomous clock field annihilates the full form. For any test,
subtract its clock speed times the field to obtain a vertical test. -/
theorem reducedOmega_canonical (κ : ℝ) (H : Input S → ℝ) (d w : Input S) :
    reducedOmega κ H d (canonicalField κ H d) w = 0 := by
  have hv (z : Input S) (hz : z.1 = 0) :
      reducedOmega κ H d (canonicalField κ H d) z = 0 := by
    obtain ⟨s,y,q⟩ := z
    change s = 0 at hz
    subst s
    rw [reducedOmega_apply]
    simp only [mul_zero, zero_sub, show (canonicalField κ H d).1 = 1 from rfl,
      mul_one, mul_neg, ← sub_eq_add_neg, sub_eq_zero]
    simpa only [mul_comm] using canonicalField_pair κ H d y q
  have h := hv (w - w.1 • canonicalField κ H d) (by simp [canonicalField])
  simpa only [map_sub, map_smul, reducedOmega_self, smul_zero, sub_zero] using h

/-- On variations with zero clock speed the TT coordinate probes separate
vectors. This also covers the empty chart. -/
theorem reducedOmega_vertical_zero (κ : ℝ) (H : Input S → ℝ) (d v : Input S)
    (hs : v.1 = 0) (hv : ∀ w, reducedOmega κ H d v w = 0) : v = 0 := by
  classical
  refine Prod.ext hs (Prod.ext ?_ ?_)
  · funext i b
    simpa [reducedOmega_apply, hs, unitCoord, mul_ite, -Fin.sum_univ_two,
      -Finset.univ_eq_attach] using hv (0,0,unitCoord i b)
  · funext i b
    simpa [reducedOmega_apply, hs, unitCoord, mul_ite, -Fin.sum_univ_two,
      -Finset.univ_eq_attach] using hv (0,unitCoord i b,0)

/-- Before restricting the variations, the only freedom is clock speed. -/
theorem reducedOmega_kernel_iff (κ : ℝ) (H : Input S → ℝ) (d v : Input S) :
    (∀ w, reducedOmega κ H d v w = 0) ↔ v = v.1 • canonicalField κ H d := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    refine reducedOmega_vertical_zero κ H d _ (by simp [canonicalField]) fun w => ?_
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h,
      reducedOmega_canonical, smul_zero, sub_zero]
  · intro h w
    rw [h, map_smul, LinearMap.smul_apply, reducedOmega_canonical, smul_zero]

#print axioms reducedOmega_canonical
#print axioms reducedOmega_vertical_zero
#print axioms reducedOmega_kernel_iff
#print axioms reducedOneForm_covector
#print axioms reducedOneForm_hasFDerivAt
#print axioms minusExterior_reduced
#print axioms reducedOmega_apply
#print axioms reducedOmega_skew
#print axioms reducedOmega_self
end ADM.Quantum.LatticeChart
