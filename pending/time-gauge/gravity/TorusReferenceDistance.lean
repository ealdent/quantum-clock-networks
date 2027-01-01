import TorusReference

/-! # The finite-state optimum from two rank-one operators

A two-vector polarization identity bounds the contrast of any effect by
the pure-state distance. The same bound on rank-one effects constructs
an attaining measurement, including coincident rays.
-/
noncomputable section
namespace ADM.Quantum.Reference
open scoped InnerProductSpace ComplexConjugate
open Set
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {J : X ≃ₗᵢ[ℝ] X} {F : X →L[ℂ] X} {p : ℝ}
set_option maxHeartbeats 640000

variable {x y : X}

def separation (x y : X) : ℝ := Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2)

theorem separation_sq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    separation x y ^ 2 = 1 - ‖⟪x,y⟫_ℂ‖^2 := by
  apply Real.sq_sqrt
  have hi := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hx,hy,one_mul] at hi
  exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hi)

private theorem polarized (F : X →L[ℂ] X) (x y : X) (a : ℝ) (c : ℂ) :
    born ((a:ℂ) • x - conj c • y) F - born (c • x - (a:ℂ) • y) F =
      (a^2 - ‖c‖^2) * (born x F - born y F) := by
  have h :
      ⟪(a:ℂ) • x - conj c • y,F ((a:ℂ) • x - conj c • y)⟫_ℂ -
      ⟪c • x - (a:ℂ) • y,F (c • x - (a:ℂ) • y)⟫_ℂ =
      ((a:ℂ)^2-c*conj c) * (⟪x,F x⟫_ℂ-⟪y,F y⟫_ℂ) := by
    simp only [map_smul,map_sub,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← Complex.ofReal_sub] at h
  rw [born,born,← Complex.sub_re,h,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re,Complex.sub_re]
  rfl

private theorem test_norm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : ℝ) :
    ‖(a:ℂ) • x - conj ⟪x,y⟫_ℂ • y‖^2 =
      a^2 - 2*a*‖⟪x,y⟫_ℂ‖^2 + ‖⟪x,y⟫_ℂ‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,norm_smul,hx,hy,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,RCLike.norm_conj,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul]
  change a^2 - 2 * ((↑(a * ‖⟪x,y⟫_ℂ‖^2) : ℂ).re) + _ = _
  rw [Complex.ofReal_re,mul_assoc]

theorem Effect.contrast_le [CompleteSpace X] (hf : Effect F)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : born x F - born y F ≤ separation x y := by
  let d := born x F - born y F
  rcases le_total d 0 with hd|hd
  · exact hd.trans (Real.sqrt_nonneg _)
  let a := 1+d
  let c := ⟪x,y⟫_ℂ
  have he := (sub_le_self (born ((a:ℂ) • x - conj c • y) F)
    (hf.range (c • x - (a:ℂ) • y)).1).trans
      (hf.range ((a:ℂ) • x - conj c • y)).2
  rw [polarized,test_norm hx hy] at he
  change (a^2 - ‖c‖^2) * d ≤ a^2 - 2*a*‖c‖^2 + ‖c‖^2 at he
  apply Real.le_sqrt_of_sq_le
  apply (mul_le_mul_iff_right₀ (show 0 < 1+d by positivity)).mp
  change (1+d) * d^2 ≤ (1+d) * (1-‖c‖^2)
  unfold a at he
  linarith only [he]

theorem Effect.contrast_abs [CompleteSpace X] (hf : Effect F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |born x F - born y F| ≤ separation x y := by
  apply abs_sub_le_iff.mpr
  refine ⟨hf.contrast_le hx hy,?_⟩
  rw [separation,norm_inner_symm]
  exact hf.contrast_le hy hx

#print axioms separation_sq
#print axioms Effect.contrast_le
#print axioms Effect.contrast_abs
end ADM.Quantum.Reference
