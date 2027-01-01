import TorusUnitary
import TorusAntiWick

/-! # One fixed yes/no effect and its exact time derivative -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] TorusUnitary.Path.realE

def effect (p : E) : E →L[ℂ] E := (innerSL ℂ p).smulRight p

def probability (p x : E) := ‖⟪p,x⟫_ℂ‖^2

theorem effect_apply (p x : E) : effect p x = ⟪p,x⟫_ℂ • p := rfl

theorem effect_idempotent (p : E) (hp : ‖p‖ = 1) : effect p * effect p = effect p := by
  apply ContinuousLinearMap.ext
  intro x
  change effect p (effect p x) = _
  rw [effect_apply,effect_apply,inner_smul_right,inner_self_eq_norm_sq_to_K,hp]
  simp

theorem effect_selfAdjoint [CompleteSpace E] (p : E) : IsSelfAdjoint (effect p) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪effect p x,y⟫_ℂ = ⟪x,effect p y⟫_ℂ
  rw [effect_apply,effect_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem expectation (p x : E) : ⟪x,effect p x⟫_ℂ = (probability p x : ℂ) := by
  rw [effect_apply,inner_smul_right,← inner_conj_symm x p,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,probability]

theorem probability_mem (p x : E) (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    probability p x ∈ Icc (0:ℝ) 1 := by
  have h : ‖⟪p,x⟫_ℂ‖ ≤ 1 := by simpa [hp,hx] using norm_inner_le_norm (𝕜:=ℂ) p x
  exact ⟨sq_nonneg _,by simpa [probability] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩

variable [CompleteSpace E]
variable (A : Path E) (κ s t : ℝ) (p x : E)

def read (t : ℝ) : ℝ := probability p (A.U κ s t x)

theorem read_initial : read A κ s p x s = probability p x := by
  rw [read,A.U_self]; rfl

theorem read_mem (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) : read A κ s p x t ∈ Icc (0:ℝ) 1 :=
  probability_mem _ _ hp ((A.U_norm κ s t x).trans hx)

theorem amplitude_derivative :
    HasDerivAt (fun u => ⟪p,A.U κ s u x⟫_ℂ) ⟪p,deriv (A.U κ s) t x⟫_ℂ t := by
  have h := (hasDerivAt_const t p).inner ℂ (A.U_solves κ s x t (mem_univ _))
  rw [inner_zero_left,add_zero] at h
  rw [A.derivative]
  exact h

theorem read_derivative :
    HasDerivAt (read A κ s p x)
      (2 * ⟪⟪p,A.U κ s t x⟫_ℂ,⟪p,deriv (A.U κ s) t x⟫_ℂ⟫_ℝ) t :=
  (amplitude_derivative A κ s t p x).norm_sq

theorem read_continuous : Continuous (read A κ s p x) :=
  continuous_iff_continuousAt.mpr fun u => (read_derivative A κ s u p x).continuousAt

theorem initial_current :
    HasDerivAt (read A κ s p x)
      (2 * κ * (⟪p,A.H s x⟫_ℂ * conj ⟪p,x⟫_ℂ).im) s := by
  refine (read_derivative A κ s s p x).congr_deriv ?_
  rw [A.derivative,A.U_self,mul_one,ContinuousLinearMap.one_apply,A.generator_apply,
    inner_smul_right,Complex.inner,mul_assoc,mul_assoc]
  simp only [neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.im_ofReal_mul]
  ring

theorem deriv_continuous : Continuous (deriv (read A κ s p x)) := by
  have h : Continuous (deriv (A.U κ s)) := by
    rw [show deriv (A.U κ s) = fun t => A.generator κ t * A.U κ s t from
      funext (A.derivative κ s)]
    exact (A.generator_continuous κ).mul (A.U_continuous κ s)
  have hv := (A.U_continuous κ s).clm_apply (continuous_const (y:=x))
  have hd := h.clm_apply (continuous_const (y:=x))
  simp_rw [show deriv (read A κ s p x) = fun t =>
    2 * ⟪⟪p,A.U κ s t x⟫_ℂ,⟪p,deriv (A.U κ s) t x⟫_ℂ⟫_ℝ from
      funext fun t => (read_derivative A κ s t p x).deriv]
  exact continuous_const.mul ((continuous_const.inner hv).inner (continuous_const.inner hd))

#print axioms effect_selfAdjoint
#print axioms initial_current
#print axioms deriv_continuous

end ADM.Quantum.TorusRead
