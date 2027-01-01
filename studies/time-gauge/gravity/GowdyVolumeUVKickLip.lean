import GowdyVolumeUVKickLipRow

/-! # Strong derivative and global bound for the centered shear

The integral of the translated velocity agrees with the displacement
against each squeezed ray. Density turns the scalar identities into a
Hilbert-space identity. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Weyl (phase phase_cont phase_zero)
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3200

private theorem velocity_continuous (j : ℕ) :
    Continuous (fun t => centered t (kickVelocity j)) :=
  centered_joint.comp (f := fun t : ℝ => (t,kickVelocity j))
    (continuous_id.prodMk continuous_const)

theorem centered_ket_integral (j : ℕ) (g : ℝ) :
    (∫ t in (0:ℝ)..g, centered t (kickVelocity j)) = centered g (ket j) - ket j := by
  let F (s : ℝ) := ∫ t in (0:ℝ)..s, centered t (kickVelocity j)
  have hc := velocity_continuous j
  have hd (s : ℝ) : HasDerivAt F (centered s (kickVelocity j)) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  change F g = _
  apply ext_inner_right ℂ
  refine ray_induction (fun x => ⟪F g,x⟫_ℂ = ⟪centered g (ket j) - ket j,x⟫_ℂ)
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    (by simp) (fun x y hx hy => by simp only [inner_add_right,hx,hy])
    (fun c x hx => by simp only [inner_smul_right,hx]) ?_
  intro z
  let h (s : ℝ) := ⟪F s,ray z⟫_ℂ - ⟪centered s (ket j),ray z⟫_ℂ
  have hh (s : ℝ) : HasDerivAt h 0 s := by
    refine (((hd s).inner ℂ (hasDerivAt_const s (ray z))).sub
      (centered_ket_ray_deriv s j z)).congr_deriv ?_
    rw [inner_zero_right,zero_add,sub_self]
  have he := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) g 0
  have hf : F 0 = 0 := intervalIntegral.integral_same
  unfold h at he
  rw [hf,inner_zero_left,centered_zero] at he
  rw [inner_sub_left]
  exact sub_eq_iff_eq_add.mp he |>.trans (by abel)

theorem centered_ket_deriv (j : ℕ) (g : ℝ) :
    HasDerivAt (fun t => centered t (ket j)) (centered g (kickVelocity j)) g := by
  have hc := velocity_continuous j
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 g)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (ket j)
  simpa only [centered_ket_integral,sub_add_cancel] using h

theorem centered_vac_strong :
    HasDerivAt (fun g => centered g (ket 0)) ((Complex.I/2) • ket 1) 0 := by
  simpa [centered_zero,kickVelocity] using centered_ket_deriv 0 0

theorem centered_vac_deriv :
    HasDerivAt (fun g => centered g (ket 0) 1) (Complex.I/2) 0 := by
  have h := ((coordinate 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 centered_vac_strong
  change HasDerivAt (fun g => coordinate 1 (centered g (ket 0)))
    (coordinate 1 ((Complex.I/2) • ket 1)) 0 at h
  simpa only [coordinate_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,
    if_true,mul_one] using h

theorem centered_ket_bound (j : ℕ) (g : ℝ) :
    ‖centered g (ket j) - ket j‖ ≤ ‖kickVelocity j‖ * |g| := by
  rw [← centered_ket_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := g) (f := fun t => centered t (kickVelocity j))
    (fun t _ => ((centered t).norm_map (kickVelocity j)).le)
  simpa only [sub_zero] using h

theorem centered_ket_lip (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, ‖centered g (ket j) - ket j‖ ≤ C * |g| :=
  ⟨‖kickVelocity j‖,norm_nonneg _,centered_ket_bound j⟩

#print axioms centered_ket_integral
#print axioms centered_ket_deriv
#print axioms centered_vac_strong
#print axioms centered_vac_deriv
#print axioms centered_ket_bound
#print axioms centered_ket_lip

end ADM.Gowdy.VolumeUV
