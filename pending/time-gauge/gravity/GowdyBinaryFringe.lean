import GowdyBinaryBase

/-! # Determining a unitary from two binary interference settings -/

noncomputable section
namespace ADM.Gowdy.Binary
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Plus-port weight, with the setting selecting reference phase one or i. -/
def fringe (V : H ≃ₗᵢ[ℂ] H) (b : Bool) (x : H) : ℝ :=
  ‖(1/2:ℝ) • (x + (if b then (1:ℂ) else Complex.I) • V x)‖^2

theorem fringe_true {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E ≃ₗᵢ[ℂ] E) (x : E) : fringe V true x = ‖port V true x‖^2 := by
  simp [fringe,port_true]

/-- Each setting gives two complementary weights. -/
theorem fringe_pair (V : H ≃ₗᵢ[ℂ] H) (b : Bool) (x : H) :
    fringe V b x + ‖(1/2:ℝ) • (x - (if b then (1:ℂ) else Complex.I) • V x)‖^2 =
      ‖x‖^2 := by
  let z := if b then (1:ℂ) else Complex.I
  have hz : ‖z‖ = 1 := by cases b <;> simp [z]
  have hp := parallelogram_law_with_norm ℂ x (z • V x)
  rw [norm_smul,hz,one_mul,V.norm_map] at hp
  unfold fringe
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hp]

theorem fringe_false_unit (V : H ≃ₗᵢ[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    fringe V false x + ‖(1/2:ℝ) • (x - Complex.I • V x)‖^2 = 1 := by
  simpa [hx] using fringe_pair V false x

theorem fringe_mem (V : H ≃ₗᵢ[ℂ] H) (b : Bool) {x : H} (hx : ‖x‖ = 1) :
    fringe V b x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have h := fringe_pair V b x
  rw [hx,one_pow] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h.le

/-- The two settings read the real and imaginary parts of the same quadratic form. -/
theorem fringe_eq (V : H ≃ₗᵢ[ℂ] H) (b : Bool) (x : H) :
    fringe V b x = (‖x‖^2 + if b then (⟪V x,x⟫_ℂ).re else (⟪V x,x⟫_ℂ).im) / 2 := by
  unfold fringe
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,add_comm x,
    norm_add_sq (𝕜 := ℂ),norm_smul,V.norm_map,inner_smul_left,RCLike.re_to_complex]
  cases b <;> simp <;> ring

/-- Complex polarization needs only normalized preparations in both settings. -/
theorem fringe_ext {U V : H ≃ₗᵢ[ℂ] H}
    (h : ∀ b x, ‖x‖ = 1 → fringe U b x = fringe V b x) : U = V := by
  have hu (x : H) (hx : ‖x‖ = 1) : ⟪U x,x⟫_ℂ = ⟪V x,x⟫_ℂ := by
    have hr := h true x hx
    have hi := h false x hx
    simp only [fringe_eq, Bool.false_eq_true, if_false, if_true] at hr hi
    exact Complex.ext (by linarith only [hr]) (by linarith only [hi])
  have he : U.toLinearEquiv.toLinearMap = V.toLinearEquiv.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪U x,x⟫_ℂ = ⟪V x,x⟫_ℂ
    by_cases hx : x = 0
    · simp [hx]
    have hz : (‖x‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
    have hd := hu _ (norm_smul_inv_norm (𝕜 := ℂ) hx)
    simp only [map_smul,inner_smul_left,inner_smul_right] at hd
    have hconj : conj ((‖x‖ : ℂ)⁻¹) ≠ 0 := by rwa [map_inv₀,Complex.conj_ofReal]
    exact mul_left_cancel₀ hconj (mul_left_cancel₀ hz hd)
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun he x

#print axioms fringe
#print axioms fringe_true
#print axioms fringe_pair
#print axioms fringe_false_unit
#print axioms fringe_mem
#print axioms fringe_eq
#print axioms fringe_ext

end ADM.Gowdy.Binary
