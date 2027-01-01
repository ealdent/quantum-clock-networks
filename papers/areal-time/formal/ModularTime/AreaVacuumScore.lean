import ModularTime.AreaEarlyBayes

/-! Weighted information inequality with a bounded or smoothed error
function. The Hilbert vector q is the square root of a likelihood and
r is the square root of the prior. No division by r or q is needed. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open Real MeasureTheory Set
open scoped InnerProductSpace
set_option maxHeartbeats 1750000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E →L[ℝ] E} {q v e : ℝ → E} {r dr g dg : ℝ → ℝ} {u w : ℝ}

def score (r dr g dg : ℝ → ℝ) (q v : ℝ → E) (u : ℝ) :=
  (dg u*r u+2*g u*dr u) • q u + (2*g u*r u) • v u

def scoreCost (r dr g dg : ℝ → ℝ) (v : ℝ → E) (u : ℝ) :=
  (dg u*r u+2*g u*dr u)^2+(g u*r u)^2*(4*‖v u‖^2)

def term (r g : ℝ → ℝ) (q : ℝ → E) (X : ℝ → E →L[ℝ] E) (u : ℝ) :=
  g u*(r u)^2*⟪q u,X u (q u)⟫_ℝ

theorem score_sq (h1 : ‖q u‖ = 1) (hv : ⟪q u,v u⟫_ℝ=0) :
    ‖score r dr g dg q v u‖^2=scoreCost r dr g dg v u := by
  simp only [score,scoreCost,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,norm_smul,mul_pow,norm_eq_abs,sq_abs,h1,hv]
  ring

theorem term_deriv (hX : ∀ y z, ⟪X u y,z⟫_ℝ=⟪y,X u z⟫_ℝ)
    (hr : HasDerivAt r (dr u) u) (hg : HasDerivAt g (dg u) u)
    (hq : HasDerivAt q (v u) u)
    (hx : HasDerivAt (fun t => X t (q t)) (X u (v u)-e u) u) :
    HasDerivAt (term r g q X)
      (⟪score r dr g dg q v u,r u • X u (q u)⟫_ℝ - g u*(r u)^2*⟪q u,e u⟫_ℝ) u := by
  have hi : HasDerivAt (fun t => ⟪q t,X t (q t)⟫_ℝ)
      (⟪q u,X u (v u)-e u⟫_ℝ+⟪v u,X u (q u)⟫_ℝ) u :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (B:=innerSL ℝ) hq hx
  convert (hg.mul (hr.pow 2)).mul hi using 1
  simp only [score,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    inner_sub_right,Pi.mul_apply,Pi.pow_apply]
  rw [← hX (q u) (v u),real_inner_comm (v u) (X u (q u))]
  ring

theorem score_square (hw : 0 < w) (x y : E) :
    2*⟪x,y⟫_ℝ - ‖x‖^2/w ≤ w*‖y‖^2 := by
  have hh := sq_nonneg ‖x-w • y‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,norm_eq_abs,sq_abs] at hh
  apply le_of_mul_le_mul_right _ hw
  rw [sub_mul,div_mul_cancel₀ _ hw.ne']
  linarith only [hh]

end ModularTime.Gowdy.VacuumReadout
