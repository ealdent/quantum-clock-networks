import ClockFlow.Occupation
import ClockFlow.Unitary

/-! The slope diagnostic controls operator-valued changes. Work directly
with norm inequalities, without a choice of eigenbasis or dimension. -/
noncomputable section
namespace ClockFlow.Fine
open Complex
open scoped ComplexConjugate
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {T : G →ₗ[ℂ] G} {x u : G} {h z : ℝ}

def small (T : G →ₗ[ℂ] G) := ∀ x, ‖T x‖ ≤ ‖x‖

def input (T : G →ₗ[ℂ] G) (h z : ℝ) (x : G) := x + ((h:ℂ)-I*z) • T x
def output (T : G →ₗ[ℂ] G) (h z : ℝ) (x : G) := x + ((h:ℂ)+I*z) • T x

theorem input_sq (t : T.IsSymmetric) (h z : ℝ) (x : G) :
    ‖input T h z x‖^2 =
      ‖x‖^2 + 2*h*(inner ℂ x (T x)).re + load2 h z * ‖T x‖^2 := by
  have q : conj (inner ℂ x (T x)) = inner ℂ x (T x) :=
    (inner_conj_symm _ _).trans (t x x)
  have e : (inner ℂ x (T x)).im = 0 := by
    have y := congrArg Complex.im q
    rw [conj_im] at y
    linarith
  rw [input,norm_add_sq (𝕜 := ℂ),inner_smul_right,RCLike.re_to_complex,
    norm_smul,mul_pow,Complex.sq_norm]
  simp [load2,normSq_apply,e]
  ring

theorem lower (t : T.IsSymmetric) (c : small T) (g : load2 h z ≤ 1) (x : G) :
    den (-|h|) z * ‖T x‖^2 ≤ ‖input T h z x‖^2 := by
  have a := (Complex.abs_re_le_norm (inner ℂ x (T x))).trans (norm_inner_le_norm _ _)
  have e : 2*|h*(inner ℂ x (T x)).re| ≤ |h| * (‖x‖^2 + ‖T x‖^2) := by
    rw [abs_mul,← mul_assoc,mul_comm 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
    nlinarith [sq_nonneg (‖x‖-‖T x‖)]
  have b : |h| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    unfold load2 at g
    nlinarith
  have p := mul_nonneg (sub_nonneg.mpr b)
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (c x) 2))
  rw [input_sq t,den,load2]
  have d := neg_le_abs (h*(inner ℂ x (T x)).re)
  linarith [congrArg (fun u : ℝ => u*‖T x‖^2) (sq_abs h)]

theorem display_sq (t : T.IsSymmetric) (c : small T) (g : load2 h z ≤ 1)
    (p : 0 < z) (e : input T h z x = u) :
    ‖x-u‖^2 ≤ distance2 h z * ‖u‖^2 := by
  have r : ‖(h:ℂ)-I*z‖^2 = load2 h z := by
    rw [Complex.sq_norm]
    simp [normSq_apply,load2]
    ring
  have k := lower t c g x
  rw [e] at k
  rw [← e,input,sub_add_cancel_left,norm_neg,norm_smul,mul_pow,r]
  rw [← input.eq_def, e,distance2,div_mul_eq_mul_div,le_div_iff₀ (den_pos p _)]
  have nn : 0 ≤ load2 h z := by unfold load2; positivity
  linarith [mul_le_mul_of_nonneg_left k nn]

theorem display (t : T.IsSymmetric) (c : small T) (g : load2 h z ≤ 1)
    (p : 0 < z) (e : input T h z x = u) : ‖x-u‖ ≤ error h z * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (show 0 ≤ error h z from Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,error_sq]
  exact display_sq t c g p e

end ClockFlow.Fine
