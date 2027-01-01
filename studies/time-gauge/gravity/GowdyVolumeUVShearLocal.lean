import GowdyVolumeUVShearEvolve
import GowdyVolumeUVDressBase

/-! # The corrected one-pair unitary in sheared coordinates -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

variable {k : ℝ}

def smoothSite (k a b : ℝ) (n : ℕ) : Op Oscillator :=
  ((atSite k a n).symm.trans (dressed k a b n)).trans (atSite k b n)

theorem smoothSite_apply (k a b : ℝ) (n : ℕ) (x : Oscillator) :
    smoothSite k a b n x = atSite k b n (dressed k a b n ((atSite k a n).symm x)) := rfl

theorem smoothSite_self (k a : ℝ) (n : ℕ) (x : Oscillator) :
    smoothSite k a a n x = x := by
  rw [smoothSite_apply,dressed_self,LinearIsometryEquiv.apply_symm_apply]

theorem smoothSite_comp (k a b c : ℝ) (n : ℕ) (x : Oscillator) :
    smoothSite k b c n (smoothSite k a b n x) = smoothSite k a c n x := by
  simp only [smoothSite_apply,LinearIsometryEquiv.symm_apply_apply,dressed_comp]

def carried (w a b : ℝ) (z : Labels) :=
  kickLabel (shearRate w b) (labelStep w a b (kickLabel (-shearRate w a) z))

theorem spin_carried (w a b : ℝ) (z : Labels) :
    spin w a b z.val = phase (-(theta w a b)) • (carried w a b z).val := rfl

theorem spin_det (w a b : ℝ) (z : Labels) :
    ‖(spin w a b z.val).1‖^2 - ‖(spin w a b z.val).2‖^2 = 1 := by
  rw [spin_carried]
  simp only [Prod.smul_fst,Prod.smul_snd,norm_smul,phase_norm,one_mul]
  exact (carried w a b z).property

theorem spin_ray (w a b : ℝ) (z : Labels) :
    squeezed (spin w a b z.val).1 (spin w a b z.val).2 =
      phase (theta w a b) • ray (carried w a b z) := by
  have hh : (phase (-(theta w a b)))⁻¹ = phase (theta w a b) := by
    unfold phase
    rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,inv_inv]
  have hn : phase (-(theta w a b)) ≠ 0 :=
    norm_ne_zero_iff.mp ((phase_norm _).trans_ne one_ne_zero)
  rw [spin_carried]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ray,squeezed]
  rw [mul_div_mul_left _ _ hn,mul_inv,hh,smul_smul]

theorem smoothSite_ray (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (z : Labels) :
    smoothSite k a b n (ray z) =
      squeezed (spin (omega k n) a b z.val).1 (spin (omega k n) a b z.val).2 := by
  rw [spin_ray,smoothSite_apply,atSite,atSite,centered_symm,dressed,phased_apply,
    bare_apply hk,centered_apply,centered_apply,map_smul,map_smul,map_smul,push_ray,
    localOp_ray,push_ray,smul_smul,smul_smul,← phase_add,← phase_add]
  congr 1
  congr 1
  linarith only [shearRate_theta (omega k n) a b]

#print axioms smoothSite
#print axioms smoothSite_apply
#print axioms smoothSite_self
#print axioms smoothSite_comp
#print axioms carried
#print axioms spin_carried
#print axioms spin_det
#print axioms spin_ray
#print axioms smoothSite_ray

end ADM.Gowdy.VolumeUV
