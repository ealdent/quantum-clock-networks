import GowdyVolumeSeamBase
import GowdyVolumeInfluence
import GowdyVolumeAccelBase

/-! # Comparing a trajectory with an unperturbed Heisenberg observable

Differentiating leaves exactly the commutator of the generator
difference with the pulled observable. The latter need not be symmetric.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSeam
open VolumeGraph (P C model)
open VolumeRotor (Space SiteOp lattice)
open VolumeProp
open VolumeInfluence (comm Rate pull)
open VolumeSites (Control)
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3200

open Set
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {u : ℝ → E} {v : E} {M : Model E} {t s k h : ℝ}

private theorem cancel (H Y T : E →L[ℂ] E) (hY : IsSelfAdjoint Y) (x : E) :
    ⟪x, ((-Complex.I) • comm H T) x + T ((-Complex.I) • Y x)⟫_ℂ +
        ⟪(-Complex.I) • Y x,T x⟫_ℂ =
      Complex.I * ⟪x,comm (Y-H) T x⟫_ℂ := by
  have hy : ⟪Y x,T x⟫_ℂ = ⟪x,Y (T x)⟫_ℂ := hY.isSymmetric x (T x)
  simp only [VolumeInfluence.comm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,map_smul,map_sub,inner_add_right,inner_smul_right,
    inner_smul_left,inner_sub_right,hy,map_neg,Complex.conj_I]
  ring

theorem expectation_derivative (M : Model E) (k r t : ℝ) (T Y : E →L[ℂ] E)
    (hY : IsSelfAdjoint Y) (hu : HasDerivAt u ((-Complex.I) • Y (u r)) r) :
    HasDerivAt (fun s => ⟪u s,pull M k s t T (u s)⟫_ℂ)
      (Complex.I * ⟪u r,comm (Y - ham M k r) (pull M k r t T) (u r)⟫_ℂ) r := by
  have h := hu.inner ℂ (VolumeAccel.operator_derivative
    (VolumeInfluence.pull_derivative M k r t T) hu)
  rw [cancel _ _ _ hY] at h
  exact h

omit [CompleteSpace E] in
theorem inner_bound (B : E →L[ℂ] E) (hv : ‖v‖ = 1) : ‖⟪v,B v⟫_ℂ‖ ≤ ‖B‖ := by
  refine (norm_inner_le_norm v (B v)).trans ?_
  rw [hv,one_mul]
  simpa only [hv,mul_one] using B.le_opNorm v

theorem pulled (M : Model E) (k r t : ℝ) (T : E →L[ℂ] E) (x : E) :
    ⟪x,pull M k r t T x⟫_ℂ = ⟪U M k r t x,T (U M k r t x)⟫_ℂ := by
  rw [← (U M k r t).inner_map_map,VolumeInfluence.pull_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem perturbation (M : Model E) (k t : ℝ) (T : E →L[ℂ] E) (Y : ℝ → E →L[ℂ] E)
    (hY : ∀ r, IsSelfAdjoint (Y r)) (h₀ : u 0 = v)
    (hn : ∀ r, ‖u r‖ = 1)
    (hu : ∀ r, HasDerivAt u ((-Complex.I) • Y r (u r)) r)
    {D : ℝ} (hc : ∀ r ∈ uIcc 0 t,
      ‖comm (Y r - ham M k r) (pull M k r t T)‖ ≤ D) :
    ‖⟪U M k 0 t v,T (U M k 0 t v)⟫_ℂ - ⟪u t,T (u t)⟫_ℂ‖ ≤ D*|t| := by
  let f : ℝ → ℂ := fun r => ⟪u r,pull M k r t T (u r)⟫_ℂ
  have hd (r : ℝ) : HasDerivAt f
      (Complex.I * ⟪u r,comm (Y r - ham M k r) (pull M k r t T) (u r)⟫_ℂ) r :=
    expectation_derivative M k r t T (Y r) (hY r) (hu r)
  have hb (r : ℝ) (hr : r ∈ uIcc 0 t) : ‖deriv f r‖ ≤ D := by
    rw [(hd r).deriv,norm_mul,Complex.norm_I,one_mul]
    exact (inner_bound _ (hn r)).trans (hc r hr)
  have he := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) hb (x := 0) left_mem_uIcc (y := t) right_mem_uIcc
  rw [norm_sub_rev,sub_zero,Real.norm_eq_abs] at he
  dsimp only [f] at he
  rw [h₀,VolumeInfluence.pull_self,pulled] at he
  exact he


#print axioms expectation_derivative
#print axioms inner_bound
#print axioms pulled
#print axioms perturbation
end ADM.Gowdy.VolumeSeam
