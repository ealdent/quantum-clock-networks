import GowdySingleResponse

/-! # A bounded physical readout for a real quadrature projection

We compress the Hermitian part of a Weyl displacement to the residual
translation-fixed Hilbert space, with an extra factor one half.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def kick (u : ℝ) (a : Pair) : Label := ⟨-(u*a.1),u*a.2,0,0⟩

private theorem inverse_W (q p : ℝ) : (W q p).symm = W (-q) (-p) := by
  ext1 x
  have h := W_inv q p ((W q p).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

theorem local_inverse (i : ℕ) (a : Pair) (u : ℝ) :
    (Local i (kick u a)).symm = Local i (kick (-u) a) := by
  unfold Local site
  rw [finite_symm]
  have h : (W₂ (kick u a)).symm = W₂ (kick (-u) a) := by
    simp only [kick,W₂,pair_inverse,inverse_W,neg_zero,neg_mul,neg_neg]
  exact congrArg (finite Position₂.h {i}) (funext fun _ => h)

def localMap (i : ℕ) (a : Pair) (u : ℝ) : Sector →L[ℂ] fixed :=
  P.comp (Local i (kick u a)).toContinuousLinearEquiv.toContinuousLinearMap

theorem localMap_apply (i : ℕ) (a : Pair) (u : ℝ) (x : Sector) :
    localMap i a u x = P (Local i (kick u a) x) := rfl

def window (i : ℕ) (a : Pair) (u : ℝ) : Sector →L[ℂ] fixed :=
  ((1/4 : ℝ) : ℂ) • (localMap i a u + localMap i a (-u))

def meter (i : ℕ) (a : Pair) (u : ℝ) : fixed →L[ℂ] fixed :=
  (window i a u).comp fixed.subtypeL

theorem meter_apply (i : ℕ) (a : Pair) (u : ℝ) (x : fixed) :
    meter i a u x = ((1/4 : ℝ) : ℂ) •
      (P (Local i (kick u a) x.val) + P (Local i (kick (-u) a) x.val)) := rfl

theorem meter_symm (i : ℕ) (a : Pair) (u : ℝ) (x y : fixed) :
    ⟪meter i a u x,y⟫_ℂ = ⟪x,meter i a u y⟫_ℂ := by
  simp only [meter_apply,P,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    Complex.conj_ofReal,Submodule.inner_orthogonalProjection_eq_of_mem_left,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,
    LinearIsometryEquiv.inner_map_eq_flip,local_inverse,neg_neg,add_comm]

theorem meter_bound (i : ℕ) (a : Pair) (u : ℝ) : ‖meter i a u‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have h (v : ℝ) : ‖P (Local i (kick v a) x.val)‖ ≤ ‖x‖ :=
    (fixed.norm_orthogonalProjection_apply_le _).trans (Local i (kick v a) |>.norm_map x.val).le
  rw [meter_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (h u) (h (-u))))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  exact le_of_eq (by ring)

theorem phase_mean (x θ : ℝ) :
    ((1/4 : ℝ):ℂ) * (phase (x * Real.cos θ) + phase (-(x * Real.cos θ))) =
      (micro x θ:ℂ) := by
  rw [←phase_star]
  change _ * (_ + conj _) = _
  rw [Complex.add_conj]
  simp only [phase,micro,Complex.exp_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.mul_im,mul_zero,mul_one,sub_zero,add_zero,
    Real.exp_zero,one_mul]
  push_cast
  ring

#print axioms meter_symm
#print axioms meter_bound

end ADM.Gowdy.Single
