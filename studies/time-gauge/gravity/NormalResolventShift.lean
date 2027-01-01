import NormalResolvent

/-! # A translation controls the finest-resolution probability -/
noncomputable section
namespace ADM.Quantum.NormalField.Resolution
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {B P Q T : Op D} {x z w : D} {a b : ℝ}

theorem shift (h : Solves T x z) (t : Sym j T) (p : Sym j P)
    (rate : move P T = (b:ℂ) • (1:Op D)) :
    2 * (⟪j (P x),j (T z)⟫_ℂ).im = b * (‖j (T z)‖^2 - ‖j z‖^2) := by
  have e (y : D) : P (T y) = T (P y) - Complex.I • ((b:ℂ) • y) :=
    recover (show move P T y = (b:ℂ) • y by rw [rate]; rfl)
  have u : T (P (T z)) = P (T (T z)) + Complex.I • ((b:ℂ) • T z) := by
    rw [e (T z),sub_add_cancel]
  have r : ⟪j (P x),j (T z)⟫_ℂ = ⟪j (T z),j (P x)⟫_ℂ -
      Complex.I * ((b:ℂ) * (‖j z‖:ℂ)^2) +
      Complex.I * ((b:ℂ) * (‖j (T z)‖:ℂ)^2) := by
    rw [p x,← h,map_add,inner_add_left,t (T z) (P (T z)),u,e z,map_sub,map_add,
      map_smul,map_smul,map_smul,map_smul,inner_sub_right,inner_add_right,← t z (P z),
      inner_smul_right,inner_smul_right,inner_smul_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,map_add,map_add,inner_add_right]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    ring
  rw [← inner_conj_symm (𝕜 := ℂ) (j (T z)) (j (P x))] at r
  have d := congrArg Complex.im r
  simp only [Complex.add_im,Complex.sub_im,Complex.conj_im,Complex.I_mul_im,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at d
  linarith

theorem shell (h : Solves T x z) (t : Sym j T) (hx : ‖j x‖ = 1)
    (s : Sym j B) (rate : move B T = (a:ℂ) • T) (ha : 0 < a) :
    ‖j (T z)‖^2 ≤ ‖j (B x)‖/a := by
  rw [le_div_iff₀ ha,mul_comm,← response h t s rate]
  exact (le_abs_self _).trans ((im_bound _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_bounds h t hx).1))

theorem fine (h : Solves T x z) (t : Sym j T) (hx : ‖j x‖ = 1)
    (p : Sym j P) (rate : move P T = (b:ℂ) • (1:Op D)) (hb : 0 < b) :
    signal j x z ≤ 2 * ‖j (T z)‖^2 + 2 * ‖j (P x)‖/b := by
  have e := (im_bound (j (P x)) (j (T z))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_bounds h t hx).2)
  rw [signal_formula h t,← sub_le_iff_le_add',le_div_iff₀ hb]
  linarith only [shift h t p rate,(abs_le.mp e).1]
#print axioms shift
#print axioms shell
#print axioms fine
end ADM.Quantum.NormalField.Resolution
