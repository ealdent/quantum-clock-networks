import ConeEnergyMoving

/-! # Exact local energy balance with a complex forcing term -/
noncomputable section
namespace ADM.Cone.Energy
open MeasureTheory Set Filter KG
open scoped Interval Topology RealInnerProductSpace
set_option maxHeartbeats 840000

/-- Regularity is global for the differentiation lemmas. The equation
and sign conditions need only hold on the indicated time slab. -/
structure Control (m b V : ℝ) (A : ℝ → ℝ) (L : Scalar) (w F : Field) : Prop where
  smoothA : ContDiff ℝ 1 A
  smoothL : ContDiff ℝ 1 L
  smoothW : ContDiff ℝ 2 w
  contF : Continuous F
  mass : 0 < m
  speed : 0 ≤ b
  time : 1 ≤ V
  posA : ∀ t ∈ Icc 1 V, 0 < A t
  boundA : ∀ t ∈ Icc 1 V, A t ≤ b^2
  boundL : ∀ t ∈ Icc 1 V, ∀ x, m^2 ≤ L (t,x)
  decA : ∀ t ∈ Icc 1 V, deriv A t ≤ 0
  decL : ∀ t ∈ Icc 1 V, ∀ x, deriv (fun u => L (u,x)) t ≤ 0
  eqn : ∀ t ∈ Icc 1 V, ∀ x, dt (dt w) (t,x) =
    (A t:ℂ) * dx (dx w) (t,x) - (L (t,x):ℂ) * w (t,x) + F (t,x)

def square (w : Field) (p : ℝ × ℝ) := ‖w p‖^2

def density (A : ℝ → ℝ) (L : Scalar) (w : Field) (p : ℝ × ℝ) :=
  ‖dt w p‖^2 + A p.1 * ‖dx w p‖^2 + L p * ‖w p‖^2

def flux (A : ℝ → ℝ) (w : Field) (p : ℝ × ℝ) :=
  2 * A p.1 * ⟪dt w p, dx w p⟫

def slope (A : ℝ → ℝ) (L : Scalar) (w : Field) (p : ℝ × ℝ) :=
  2 * ⟪dt w p, dt (dt w) p⟫ +
    (deriv A p.1 * ‖dx w p‖^2 + A p.1 * (2 * ⟪dx w p, dt (dx w) p⟫)) +
    (deriv (fun u => L (u,p.2)) p.1 * ‖w p‖^2 + L p * (2 * ⟪w p, dt w p⟫))

def divergence (A : ℝ → ℝ) (w : Field) (p : ℝ × ℝ) :=
  2 * A p.1 * (⟪dt w p, dx (dx w) p⟫ + ⟪dt (dx w) p, dx w p⟫)

def slab (h : Scalar) (x₀ R t : ℝ) := ∫ x in (x₀ - R)..(x₀ + R), h (t,x)

variable {m b V : ℝ} {A : ℝ → ℝ} {L : Scalar} {w F : Field}

private theorem time_cont (hl : ContDiff ℝ 1 L) :
    Continuous (fun p : ℝ × ℝ => deriv (fun u => L (u,p.2)) p.1) := by
  have h (p : ℝ × ℝ) : HasDerivAt (fun u => L (u,p.2)) (fderiv ℝ L p (1,0)) p.1 :=
    ((hl.differentiable le_rfl) p).hasFDerivAt.comp_hasDerivAt (f := fun u => (u,p.2))
      p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have e : (fun p : ℝ × ℝ => deriv (fun u => L (u,p.2)) p.1) =
      fun p => fderiv ℝ L p (1,0) := funext fun p => (h p).deriv
  rw [e]
  exact ((hl.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

namespace Control
variable (h : Control m b V A L w F)
include h

theorem density_cont : Continuous (density A L w) := by
  have ha := h.smoothA.continuous
  have hl := h.smoothL.continuous
  have ht := (dt_smooth h.smoothW).continuous
  have hx := (dx_smooth h.smoothW).continuous
  have hw := h.smoothW.continuous
  exact ((ht.norm.pow 2).add ((ha.comp continuous_fst).mul (hx.norm.pow 2))).add
    (hl.mul (hw.norm.pow 2))

theorem divergence_cont : Continuous (divergence A w) := by
  have ha := h.smoothA.continuous
  have ht := (dt_smooth h.smoothW).continuous
  have hx := (dx_smooth h.smoothW).continuous
  have hxx := dxx_cont h.smoothW
  have htx := dt_dx_cont h.smoothW
  exact (continuous_const.mul (ha.comp continuous_fst)).mul
    ((ht.inner hxx).add (htx.inner hx))

theorem slope_cont : Continuous (slope A L w) := by
  have ha := h.smoothA.continuous
  have hl := h.smoothL.continuous
  have hA := h.smoothA.continuous_deriv le_rfl
  have hL := time_cont h.smoothL
  have ht := (dt_smooth h.smoothW).continuous
  have hx := (dx_smooth h.smoothW).continuous
  have htt := dtt_cont h.smoothW
  have htx := dt_dx_cont h.smoothW
  have hw := h.smoothW.continuous
  unfold slope
  exact (continuous_const.mul (ht.inner htt)).add
    ((hA.comp continuous_fst).mul (hx.norm.pow 2) |>.add
      ((ha.comp continuous_fst).mul (continuous_const.mul (hx.inner htx)))) |>.add
    ((hL.mul (hw.norm.pow 2)).add (hl.mul (continuous_const.mul (hw.inner ht))))

theorem density_deriv (t x : ℝ) :
    HasDerivAt (fun u => density A L w (u,x)) (slope A L w (t,x)) t := by
  have hL : Differentiable ℝ (fun u => L (u,x)) :=
    (h.smoothL.differentiable le_rfl).comp (differentiable_id.prodMk (differentiable_const x))
  exact ((has_dtt h.smoothW t x).norm_sq.add
    (((h.smoothA.differentiable le_rfl) t).hasDerivAt.mul (has_dt_dx h.smoothW t x).norm_sq)).add
      ((hL t).hasDerivAt.mul (has_dt h.smoothW t x).norm_sq)

theorem flux_deriv (t x : ℝ) :
    HasDerivAt (fun y => flux A w (t,y)) (divergence A w (t,x)) x :=
  ((has_dx_dt h.smoothW t x).inner ℝ (has_dxx h.smoothW t x)).const_mul (2*A t)

theorem balance {t : ℝ} (ht : t ∈ Icc 1 V) (x : ℝ) :
    slope A L w (t,x) = divergence A w (t,x) + 2 * ⟪dt w (t,x), F (t,x)⟫ +
    deriv A t * ‖dx w (t,x)‖^2 + deriv (fun u => L (u,x)) t * ‖w (t,x)‖^2 := by
  rw [slope, h.eqn t ht x, divergence, ← Complex.real_smul, ← Complex.real_smul,
    inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (w (t,x)) (dt w (t,x)), real_inner_comm (dx w (t,x)) (dt (dx w) (t,x))]
  ring

end Control
#print axioms Control.density_cont
#print axioms Control.divergence_cont
#print axioms Control.slope_cont
#print axioms Control.density_deriv
#print axioms Control.flux_deriv
#print axioms Control.balance
end ADM.Cone.Energy
