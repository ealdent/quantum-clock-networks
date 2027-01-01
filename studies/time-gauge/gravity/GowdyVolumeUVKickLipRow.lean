import GowdyVolumeUVDressBase
import GowdyVolumeUVKet

/-! # Infinitesimal centered shear on oscillator number states -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Weyl (phase phase_cont phase_zero)
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3200

/-- The centered phase removes the vacuum diagonal entry. -/
def kickVelocity (j : ℕ) : Oscillator :=
  (Complex.I / 2) • ((j:ℂ) • ket (j-1) + (2 * (j:ℂ)) • ket j +
    ((j:ℂ)+1) • ket (j+1))

private theorem ray_row (g : ℝ) (z : Labels) (j : ℕ) :
    HasDerivAt (fun t => centered t (ray z) j)
      (Complex.I / 2 * ((j:ℂ)*centered g (ray z) (j-1) +
        2*(j:ℂ)*centered g (ray z) j + ((j:ℂ)+1)*centered g (ray z) (j+1))) g := by
  let u (t : ℝ) := (kick t z.val).1
  let v (t : ℝ) := (kick t z.val).2
  have hs : u g + v g = z.val.1 + z.val.2 := by simp only [u,v,kick]; ring
  have hd := (((hasDerivAt_id' g).ofReal_comp.const_mul Complex.I).div_const 2).mul_const
    (z.val.1 + z.val.2)
  have du : HasDerivAt u (-(Complex.I / 2 * (u g + v g))) g := by
    rw [hs]
    exact (hd.const_sub z.val.1).congr_deriv (by simp)
  have dv : HasDerivAt v (Complex.I / 2 * (u g + v g)) g := by
    rw [hs]
    exact (hd.const_add z.val.2).congr_deriv (by simp)
  have hu : u g ≠ 0 := by
    have h : ‖u g‖^2 - ‖v g‖^2 = 1 := (kick_det g z.val).trans z.property
    exact norm_pos_iff.mp (by nlinarith only [norm_nonneg (u g),sq_nonneg ‖v g‖,h])
  let A (t : ℝ) := phase (-t/2) * (u t)⁻¹
  let R (t : ℝ) := v t / u t
  have dA : HasDerivAt A (Complex.I / 2 * A g * R g) g := by
    have hw := VolumeSubtract.phase_deriv ((hasDerivAt_id' g).neg.div_const 2)
    have he := (hasDerivAt_const g (1:ℂ)).div du hu
    simp only [Pi.div_def,one_div] at he
    refine (hw.mul he).congr_deriv ?_
    simp only [A,R,Pi.neg_apply,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp
    ring
  have dR : HasDerivAt R (Complex.I / 2 * (1+R g)^2) g := by
    refine (dv.div du hu).congr_deriv ?_
    unfold R
    field_simp
    ring
  have hform (t : ℝ) (n : ℕ) : centered t (ray z) n = A t * R t ^ n := by
    simp only [centered_apply,push_ray,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      ray_apply,kickLabel_val,A,R,u,v,mul_assoc]
  simp only [hform]
  refine (dA.mul (dR.pow j)).congr_deriv ?_
  simp only [Pi.pow_apply]
  cases j with
  | zero => simp [mul_assoc]
  | succ j =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    ring

private theorem kickVelocity_inner (x : Oscillator) (j : ℕ) :
    ⟪kickVelocity j,x⟫_ℂ =
      -(Complex.I / 2 * ((j:ℂ)*x (j-1) + 2*(j:ℂ)*x j + ((j:ℂ)+1)*x (j+1))) := by
  have he (i : ℕ) : ⟪ket i,x⟫_ℂ = x i := coordinate_apply i x
  simp only [kickVelocity,inner_smul_left,inner_add_left,he,map_add,map_mul,map_div₀,
    map_one,map_ofNat,Complex.conj_I,Complex.conj_natCast]
  ring

theorem centered_ket_ray_deriv (g : ℝ) (j : ℕ) (z : Labels) :
    HasDerivAt (fun t => ⟪centered t (ket j),ray z⟫_ℂ)
      ⟪centered g (kickVelocity j),ray z⟫_ℂ g := by
  have he (x : Oscillator) : ⟪ket j,x⟫_ℂ = x j := coordinate_apply j x
  simp only [LinearIsometryEquiv.inner_map_eq_flip,centered_symm,he,kickVelocity_inner]
  exact ((ray_row (-g) z j).scomp g (hasDerivAt_id' g).neg).congr_deriv
    (by simp)

#print axioms kickVelocity
#print axioms centered_ket_ray_deriv

end ADM.Gowdy.VolumeUV
