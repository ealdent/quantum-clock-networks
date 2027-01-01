import TorusSharpMoments
import TorusSharpLower

/-! # A bounded shear with an attained spectral edge cannot translate the vacuum -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open NormalField ShearLift
open AntiWick.Infinite Osgood
open scoped NNReal

variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {j : D →ₗ[ℂ] ↥neutral} {U P : Op D} {x : D} {i : Fin 5}
  {h k M : ℝ} {A : Detector}

theorem compatible_sym (hu : ∀ y, j (U y) = A.act (j y)) : NormalField.Sym j U := by
  have ha : IsSelfAdjoint A.act := physical_selfAdjoint _ _ _ A.invariant
  intro y z
  rw [hu,hu]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha _ _

variable (hf : Continuous f) (hC : ∀ t, |f t| ≤ C)
  (hA : ∀ z, A.value z = f (z (.inl i)).re)
  (hx : j x = vacuum) (hu : ∀ y, j (U y) = A.act (j y))
  (hh : 0 < h) (y : ↥neutral) (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
include hf hC hA hx hu hh ad

/-- A necessary decay rate for the actual vacuum spectral measure. -/
theorem decay (ccr : actAt h P U = 1)
    (hM : 0 < M) (ht : ∀ t, smear f t ≤ M - C) :
    ∃ B : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^2 * (∫ t, level C M f t ^ n * gauss t ^ 2) ≤ B := by
  let F := level C M f
  have hc : Continuous F := ((smear_continuous hf hC).add continuous_const).div_const M
  have h0 (t) : 0 ≤ F t :=
    div_nonneg (by linarith only [(abs_le.mp (smear_le hf hC t)).1]) hM.le
  have h1 (t) : F t ≤ 1 :=
    (div_le_iff₀ hM).mpr (by linarith only [ht t])
  exact normalized_bound hh x y ad (compatible_sym hu) ccr C hM _
    (fun n => integral_nonneg fun t => mul_nonneg (pow_nonneg (h0 t) n) (sq_nonneg _))
    (moment_antitone hc h0 h1) (physical_moment hf hC C M hA hx hu)

theorem no_peak {K : ℝ≥0} (hl : LipschitzWith K (smear f))
    {t₀ : ℝ} (hm : ∀ t, smear f t ≤ smear f t₀) (hp : 0 < C + smear f t₀) :
    actAt h P U ≠ 1 := by
  intro e
  let m := C + smear f t₀
  have hm' (t) : smear f t ≤ m - C := by dsimp [m]; linarith [hm t]
  have h0 (t) : 0 ≤ level C m f t :=
    div_nonneg (by linarith only [(abs_le.mp (smear_le hf hC t)).1]) hp.le
  have h1 (t) : level C m f t ≤ 1 :=
    (div_le_iff₀ hp).mpr (by linarith only [hm' t])
  have he : level C m f t₀ = 1 := (div_eq_one_iff_eq hp.ne').mpr (add_comm _ _)
  have hL : ∃ K' : ℝ≥0, LipschitzWith K' (level C m f) := by
    refine ⟨K * ‖m⁻¹‖₊,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro t r
    simp only [level,Real.dist_eq,← sub_div,add_sub_add_right_eq_sub,abs_div,NNReal.coe_mul,
      coe_nnnorm,Real.norm_eq_abs,abs_inv]
    rw [div_eq_mul_inv,mul_right_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using hl.dist_le_mul t r)
      (by positivity)
  obtain ⟨_,hL⟩ := hL
  exact peak_moments hL h0 h1 he (decay hf hC hA hx hu hh y ad e hp hm')

#print axioms compatible_sym
#print axioms decay
#print axioms no_peak

end ADM.Quantum.Sharp
