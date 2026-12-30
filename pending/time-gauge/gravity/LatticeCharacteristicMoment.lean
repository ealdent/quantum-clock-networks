import LatticeCharacteristicForm

/-! # Linearized translation charges

No rank hypothesis or fixed level is needed. The charge differential
is computed on every variation, independently of any evolution.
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

theorem moment_differentiable (d : Input S) : DifferentiableAt ℝ moment d := by
  refine differentiableAt_pi.mpr fun j => ?_
  simp_rw [moment_coord_sum]
  refine DifferentiableAt.fun_sum fun i _ => ?_
  fun_prop

/-- The differential of the jth charge is contraction of the TT form
with the jth infinitesimal translation. -/
theorem moment_fderiv (d w : Input S) (j : I) :
    fderiv ℝ moment d w j = ∑ i : ↥S, ∑ b : Fin 2,
      ((translationVelocity j d).2.1 i b * w.2.2 i b -
       (translationVelocity j d).2.2 i b * w.2.1 i b) := by
  let γ := fun t : ℝ => d + t • w
  have hγ : HasDerivAt γ w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add d
  have h := (moment_differentiable d).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
    (show d = γ 0 by simp [γ])
  refine (hasDerivAt_pi.mp h j).unique ?_
  simp only [Function.comp_apply, moment_coord_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hx (b : Fin 2) : HasDerivAt (fun t => (γ t).2.1 i b) (w.2.1 i b) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (w.2.1 i b)).const_add (d.2.1 i b)
  have hp (b : Fin 2) : HasDerivAt (fun t => (γ t).2.2 i b) (w.2.2 i b) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (w.2.2 i b)).const_add (d.2.2 i b)
  convert (((hx 0).mul (hp 1)).sub ((hx 1).mul (hp 0))).const_mul
    (i.val.1.val j : ℝ) using 1
  simp [γ, Fin.sum_univ_two, translationVelocity, rotationVelocity]
  ring

/-- The linearized fixed-charge condition. At a singular datum this need
not be the set of velocities of curves in the level set. -/
def momentKernel (d : Input S) : Submodule ℝ (Input S) :=
  LinearMap.ker (fderiv ℝ moment d).toLinearMap

theorem mem_momentKernel (d v : Input S) :
    v ∈ momentKernel d ↔ fderiv ℝ moment d v = 0 := Iff.rfl

theorem mem_momentKernel_of_curve {γ : ℝ → Input S} {t : ℝ} {v : Input S}
    (hv : HasDerivAt γ v t) (hc : ∀ᶠ r in 𝓝 t, moment (γ r) = moment (γ t)) :
    v ∈ momentKernel (γ t) := by
  have h := (moment_differentiable (γ t)).hasFDerivAt.comp_hasDerivAt t hv
  exact h.unique ((hasDerivAt_const t (moment (γ t))).congr_of_eventuallyEq hc)

theorem translationVelocity_mem_momentKernel (d : Input S) (j : I) :
    translationVelocity j d ∈ momentKernel d := by
  rw [mem_momentKernel]
  funext k
  rw [moment_fderiv]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Fin.sum_univ_two, translationVelocity, rotationVelocity]
  ring

variable {H : Input S → ℝ} {d : Input S}

/-- Translation invariance cancels the extra clock term. -/
theorem reducedOmega_translation (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) (j : I) (w : Input S) :
    reducedOmega κ H d (translationVelocity j d) w = fderiv ℝ moment d w j := by
  rw [reducedOmega_apply, translation_fderiv_zero hH hi, moment_fderiv]
  simp [translationVelocity]

theorem canonicalField_mem_momentKernel (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) :
    canonicalField κ H d ∈ momentKernel d := by
  rw [mem_momentKernel]
  funext j
  rw [← reducedOmega_translation κ hH hi, reducedOmega_skew, reducedOmega_canonical, neg_zero]
  rfl

#print axioms moment_differentiable
#print axioms moment_fderiv
#print axioms mem_momentKernel_of_curve
#print axioms translationVelocity_mem_momentKernel
#print axioms reducedOmega_translation
#print axioms canonicalField_mem_momentKernel
end ADM.Quantum.LatticeChart
