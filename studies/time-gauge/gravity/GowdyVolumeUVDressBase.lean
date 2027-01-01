import GowdyVolumeUVPush
import GowdyVolumePhaseBase

/-! # Centering the complex shear overlap

The scalar phase cancels its linear term. The remaining error in the
full complex vacuum overlap is bounded by one quarter of the squared
shear parameter on the entire real axis.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

/-- The single-oscillator shear with its vacuum energy removed. -/
def centered (g : ℝ) : Op Oscillator := phased (-g/2) (push g)

theorem centered_apply (g : ℝ) (x : Oscillator) :
    centered g x = phase (-g/2) • push g x := rfl

theorem centered_add (g h : ℝ) (x : Oscillator) :
    centered g (centered h x) = centered (g+h) x := by
  rw [centered_apply,centered_apply,centered_apply,map_smul,push_add,smul_smul,
    ← phase_add,show -g/2 + -h/2 = -(g+h)/2 by ring]

theorem centered_zero (x : Oscillator) : centered 0 x = x := by
  rw [centered_apply,neg_zero,zero_div,phase_zero,one_smul,push_zero]

theorem centered_symm (g : ℝ) : (centered g).symm = centered (-g) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (centered g).injective
  rw [LinearIsometryEquiv.apply_symm_apply,centered_add,add_neg_cancel,centered_zero]

theorem centered_joint : Continuous (fun p : ℝ × Oscillator => centered p.1 p.2) := by
  simp only [centered_apply]
  exact (phase_cont.comp (continuous_fst.neg.div_const 2)).smul push_joint

theorem centered_overlap (g : ℝ) :
    ⟪ket 0,centered g (ket 0)⟫_ℂ = phase (-g/2) * (1 - Complex.I * (g:ℂ)/2)⁻¹ := by
  rw [centered_apply,inner_smul_right,push_overlap]

private theorem phase_remainder (t : ℝ) :
    ‖phase t - 1 - (t:ℂ)*Complex.I‖ ≤ t^2 := by
  let f (s : ℝ) := phase s - 1 - (s:ℂ)*Complex.I
  have hd (s : ℝ) : HasDerivAt f ((phase s - 1)*Complex.I) s := by
    refine (((VolumeSubtract.phase_deriv (hasDerivAt_id' s)).sub_const 1).sub
      ((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    simp only [Complex.ofReal_one,one_mul,sub_mul]
  have hb (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖(phase s - 1)*Complex.I‖ ≤ |t| := by
    rw [norm_mul,Complex.norm_I,mul_one]
    simpa only [phase_zero,sub_zero] using
      (VolumePhase.phase_lipschitz s 0).trans (abs_sub_left_of_mem_uIcc hs)
  have he := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (fun s _ => (hd s).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simpa only [f,phase_zero,sub_self,Complex.ofReal_zero,zero_mul,sub_zero,
    Real.norm_eq_abs,← sq,sq_abs] using he

theorem centered_overlap_bound (g : ℝ) :
    ‖⟪ket 0,centered g (ket 0)⟫_ℂ - 1‖ ≤ g^2 / 4 := by
  let z := 1 - Complex.I * (g:ℂ)/2
  have hz : 1 ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  rw [centered_overlap,← div_eq_mul_inv,div_sub_one hn,norm_div]
  refine (div_le_self (norm_nonneg _) hz).trans ?_
  have he : phase (-g/2) - z = phase (-g/2) - 1 - ((-g/2:ℝ):ℂ)*Complex.I := by
    unfold z
    push_cast
    ring
  change ‖phase (-g/2) - z‖ ≤ _
  rw [he]
  exact (phase_remainder _).trans_eq (by ring)

/-- The site shear is proportional to the signed scale, including at zero. -/
def atSite (k b : ℝ) (n : ℕ) : Op Oscillator :=
  centered (shearRate (omega k n) b)

theorem atSite_add (k l b : ℝ) (n : ℕ) (x : Oscillator) :
    atSite k b n (atSite l b n x) = atSite (k+l) b n x := by
  simp only [atSite,centered_add,shearRate_omega,add_mul]

theorem atSite_zero (b : ℝ) (n : ℕ) (x : Oscillator) : atSite 0 b n x = x := by
  rw [atSite,shearRate_omega,zero_mul,centered_zero]

theorem atSite_symm (k b : ℝ) (n : ℕ) : (atSite k b n).symm = atSite (-k) b n := by
  simp only [atSite,centered_symm,shearRate_omega,neg_mul]

theorem atSite_joint (n : ℕ) (x : Oscillator) :
    Continuous (fun p : ℝ × ℝ => atSite p.1 p.2 n x) := by
  have hc : Continuous (fun p : ℝ × ℝ => shearRate (omega p.1 n) p.2) := by
    simp only [shearRate_omega]
    fun_prop
  have hx : Continuous (fun _ : ℝ × ℝ => x) := continuous_const
  have hy := centered_joint.comp (hc.prodMk hx)
  simpa only [Function.comp_def,atSite] using hy

#print axioms centered
#print axioms centered_apply
#print axioms centered_add
#print axioms centered_zero
#print axioms centered_symm
#print axioms centered_joint
#print axioms centered_overlap
#print axioms centered_overlap_bound
#print axioms atSite
#print axioms atSite_add
#print axioms atSite_zero
#print axioms atSite_symm
#print axioms atSite_joint

end ADM.Gowdy.VolumeUV
