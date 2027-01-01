import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Module

/- One energy for everything that moves on the universe, with any direct action between the waves. It has a lower bound, and it thins out when the volume grows.
   Nothing else is assumed about it. On a torus the lower bound is zero. On a sphere it is the energy of the curvature. -/
namespace Sinks
open Complex Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `K v` is the energy at the volume `v`, as a share of the energy of empty space. It falls at least like the power `-q` of the volume. At the start it is at most `M` and at least `-m`. -/
structure Holds (K K' : ℝ → E →L[ℂ] E) (q M m a : ℝ) : Prop where
  a0 : 0 < a
  q0 : 1 / 2 < q
  M0 : 0 < M
  m0 : 0 ≤ m
  /-- The universe is large enough: the part below zero is at most half of the energy of empty space. -/
  half : m ≤ 1 / 2
  less : m ≤ M
  sym : ∀ v, a ≤ v → ∀ x y, ⟪K v x, y⟫_ℂ = ⟪x, K v y⟫_ℂ
  low : ∀ v, a ≤ v → ∀ x, -(m * (a / v) ^ q) * ‖x‖ ^ 2 ≤ (⟪x, K v x⟫_ℂ).re
  der : ∀ v, a ≤ v → HasDerivAt K (K' v) v
  falls : ∀ v, a ≤ v → ∀ x, (⟪x, K' v x⟫_ℂ).re ≤ -(q / v) * (⟪x, K v x⟫_ℂ).re
  start : ‖K a‖ ≤ M

/-- The bound of the energy at the volume `v`. -/
noncomputable def top (q M a v : ℝ) : ℝ := M * (a / v) ^ q

theorem power {v p : ℝ} (hv : 0 < v) : HasDerivAt (fun t : ℝ => t ^ p) (p / v * v ^ p) v := by
  have h := ((Real.hasDerivAt_log hv.ne').mul_const p).exp
  have e : (fun t : ℝ => t ^ p) =ᶠ[nhds v] fun t => Real.exp (Real.log t * p) := by
    filter_upwards [lt_mem_nhds hv] with t ht
    exact Real.rpow_def_of_pos ht p
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  rw [Real.rpow_def_of_pos hv]
  field_simp

/-- The rate of an energy on a moving state. -/
theorem applied {A : ℝ → E →L[ℂ] E} {A' : E →L[ℂ] E} {x : ℝ → E} {x' : E} {v : ℝ} (hA : HasDerivAt A A' v) (hx : HasDerivAt x x' v) :
    HasDerivAt (fun t => A t (x t)) (A' (x v) + A v x') v :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt v hA).clm_apply hx

/-- The rate of the energy of a moving state. -/
theorem heated {A : ℝ → E →L[ℂ] E} {A' : E →L[ℂ] E} {x : ℝ → E} {x' : E} {v : ℝ} (hA : HasDerivAt A A' v) (sym : ∀ x y, ⟪A v x, y⟫_ℂ = ⟪x, A v y⟫_ℂ) (hx : HasDerivAt x x' v) :
    HasDerivAt (fun t => (⟪x t, A t (x t)⟫_ℂ).re) ((⟪x v, A' (x v)⟫_ℂ).re + 2 * (⟪x', A v (x v)⟫_ℂ).re) v := by
  have i := HasDerivAt.inner ℂ hx (applied hA hx)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v i).congr_deriv ?_
  have e : (⟪x v, A v x'⟫_ℂ).re = (⟪x', A v (x v)⟫_ℂ).re := by rw [← sym, ← inner_conj_symm, conj_re]
  simp only [reCLM_apply, inner_add_right, add_re, e]
  ring

/-- The rate of the size of a moving state. -/
theorem sized {x : ℝ → E} {x' : E} {v : ℝ} (hx : HasDerivAt x x' v) : HasDerivAt (fun t => ‖x t‖ ^ 2) (2 * (⟪x v, x'⟫_ℂ).re) v := by
  have i := HasDerivAt.inner ℂ hx hx
  have e : (⟪x', x v⟫_ℂ).re = (⟪x v, x'⟫_ℂ).re := by rw [← inner_conj_symm, conj_re]
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v i
  have k : (fun t => ‖x t‖ ^ 2) = Complex.reCLM ∘ fun t => ⟪x t, x t⟫_ℂ := by
    funext t
    simp only [Function.comp, reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [k]
  refine h.congr_deriv ?_
  simp only [reCLM_apply, add_re, e]
  ring

variable {K K' : ℝ → E →L[ℂ] E} {q M m a : ℝ}

theorem top_pos (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : 0 < top q M a v := by
  have := h.a0; have := h.M0
  have : 0 < a / v := div_pos h.a0 (h.a0.trans_le hv)
  unfold top; positivity

theorem top_eq (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : top q M a v = M * a ^ q * v ^ (-q) := by
  have := h.a0
  rw [top, Real.div_rpow h.a0.le (h.a0.trans_le hv).le, Real.rpow_neg (h.a0.trans_le hv).le]; ring

/-- The energy of a fixed state falls at least like the power. -/
theorem form_le (h : Holds K K' q M m a) {v w : ℝ} (hv : a ≤ v) (vw : v ≤ w) (x : E) :
    (⟪x, K w x⟫_ℂ).re ≤ (v / w) ^ q * (⟪x, K v x⟫_ℂ).re := by
  have a0 := h.a0
  have v0 := a0.trans_le hv
  have w0 := v0.trans_le vw
  have d : ∀ t ∈ Icc v w, HasDerivAt (fun t => t ^ q * (⟪x, K t x⟫_ℂ).re) (q / t * t ^ q * (⟪x, K t x⟫_ℂ).re + t ^ q * (⟪x, K' t x⟫_ℂ).re) t := fun t ht => by
    have t0 := v0.trans_le ht.1
    have k := heated (h.der t (hv.trans ht.1)) (h.sym t (hv.trans ht.1)) (hasDerivAt_const (𝕜 := ℝ) (F := E) t x)
    exact ((power t0).mul k).congr_deriv (by simp)
  have anti : AntitoneOn (fun t => t ^ q * (⟪x, K t x⟫_ℂ).re) (Icc v w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc v w) (fun t ht => (d t ht).continuousAt.continuousWithinAt) (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    have t0 := v0.trans_le ht'.1
    rw [(d t ht').deriv]
    have f := h.falls t (hv.trans ht'.1) x
    have p := Real.rpow_pos_of_pos t0 q
    have := mul_le_mul_of_nonneg_left f p.le
    calc _ ≤ q / t * t ^ q * (⟪x, K t x⟫_ℂ).re + t ^ q * (-(q / t) * (⟪x, K t x⟫_ℂ).re) := by gcongr
      _ = 0 := by ring
  have := anti (left_mem_Icc.mpr vw) (right_mem_Icc.mpr vw) vw
  have p := Real.rpow_pos_of_pos w0 q
  rw [Real.div_rpow v0.le w0.le, div_mul_eq_mul_div, le_div_iff₀ p]
  simpa [mul_comm] using this

/-- A bound for the energy of every state is a bound for what the energy does to a state. -/
theorem acts {P : E →L[ℂ] E} {c : ℝ} (sym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (c0 : 0 < c) (le : ∀ x, (⟪x, P x⟫_ℂ).re ≤ c * ‖x‖ ^ 2) (ge : ∀ x, -c * ‖x‖ ^ 2 ≤ (⟪x, P x⟫_ℂ).re) (x : E) :
    ‖P x‖ ≤ c * ‖x‖ := by
  set y : E := (c⁻¹ : ℂ) • P x with hy
  have n : ‖y‖ = c⁻¹ * ‖P x‖ := by rw [hy, norm_smul, ← ofReal_inv, norm_real, Real.norm_of_nonneg (inv_pos.mpr c0).le]
  have e1 : (⟪y, P x⟫_ℂ).re = c⁻¹ * ‖P x‖ ^ 2 := by
    rw [hy, inner_smul_left, inner_self_eq_norm_sq_to_K, ← ofReal_inv, conj_ofReal, re_ofReal_mul]
    norm_cast
  have e2 : (⟪x, P y⟫_ℂ).re = (⟪y, P x⟫_ℂ).re := by rw [← sym, ← inner_conj_symm, conj_re]
  have l1 := le (x + y)
  have l2 := ge (x - y)
  have par := parallelogram_law_with_norm ℂ x y
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, add_re, sub_re, e2, e1] at l1 l2
  have k : 4 * (c⁻¹ * ‖P x‖ ^ 2) ≤ c * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by nlinarith
  rw [n] at k
  have : ‖P x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    have k1 : c * (c⁻¹ * ‖P x‖) ^ 2 = c⁻¹ * ‖P x‖ ^ 2 := by field_simp
    have : c⁻¹ * ‖P x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by linarith
    calc _ = c * (c⁻¹ * ‖P x‖ ^ 2) := by field_simp
      _ ≤ c * (c * ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring
  exact (abs_le_of_sq_le_sq' this (by positivity)).2

/-- The energy of every state at the volume `v` is at most `top`. -/
theorem heat_le (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) (x : E) : (⟪x, K v x⟫_ℂ).re ≤ top q M a v * ‖x‖ ^ 2 := by
  have p : 0 ≤ (a / v) ^ q := Real.rpow_nonneg (div_nonneg h.a0.le (h.a0.le.trans hv)) q
  have s : (⟪x, K a x⟫_ℂ).re ≤ M * ‖x‖ ^ 2 := by
    calc _ ≤ ‖⟪x, K a x⟫_ℂ‖ := re_le_norm _
      _ ≤ ‖x‖ * ‖K a x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (M * ‖x‖) := by gcongr; exact ((K a).le_opNorm x).trans (by gcongr; exact h.start)
      _ = _ := by ring
  calc _ ≤ (a / v) ^ q * (⟪x, K a x⟫_ℂ).re := form_le h le_rfl hv x
    _ ≤ (a / v) ^ q * (M * ‖x‖ ^ 2) := by gcongr
    _ = _ := by rw [top]; ring

theorem act_le (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) (x : E) : ‖K v x‖ ≤ top q M a v * ‖x‖ :=
  acts (h.sym v hv) (top_pos h hv) (heat_le h hv) (fun y => (by
    have : 0 ≤ (a / v) ^ q := Real.rpow_nonneg (div_nonneg h.a0.le (h.a0.le.trans hv)) q
    have := h.less
    unfold top; gcongr : _ ≤ -(m * (a / v) ^ q) * ‖y‖ ^ 2).trans (h.low v hv y)) x

/-- How far below zero the energy can be at the volume `v`. It goes to zero, and its rate is known. -/
noncomputable def dip (q m a v : ℝ) : ℝ := m * (a / v) ^ q

theorem dip_nonneg (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : 0 ≤ dip q m a v :=
  mul_nonneg h.m0 (Real.rpow_nonneg (div_nonneg h.a0.le (h.a0.le.trans hv)) q)

theorem dip_le (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : dip q m a v ≤ m := by
  have : (a / v) ^ q ≤ 1 := Real.rpow_le_one (div_nonneg h.a0.le (h.a0.le.trans hv)) (div_le_one_of_le₀ hv (h.a0.le.trans hv)) (by linarith [h.q0])
  have := h.m0
  unfold dip; nlinarith

theorem dip_eq (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : dip q m a v = m * a ^ q * v ^ (-q) := by
  rw [dip, Real.div_rpow h.a0.le (h.a0.trans_le hv).le, Real.rpow_neg (h.a0.trans_le hv).le]; ring

theorem dip_rate (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : HasDerivAt (dip q m a) (-(q / v) * dip q m a v) v := by
  have v0 := h.a0.trans_le hv
  have e : dip q m a =ᶠ[nhds v] fun t => m * a ^ q * t ^ (-q) := by
    filter_upwards [lt_mem_nhds v0] with t ht
    rw [dip, Real.div_rpow h.a0.le ht.le, Real.rpow_neg ht.le]; ring
  refine (((power v0).const_mul (m * a ^ q)).congr_of_eventuallyEq e).congr_deriv ?_
  rw [dip_eq h hv]; ring

/-- The energy can rise only while it is below zero, and only slowly. -/
theorem rises_little (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) (x : E) : (⟪x, K' v x⟫_ℂ).re ≤ q / v * dip q m a v * ‖x‖ ^ 2 := by
  have p : 0 ≤ q / v := div_nonneg (by linarith [h.q0]) (h.a0.le.trans hv)
  have := mul_le_mul_of_nonneg_left (h.low v hv x) p
  have := h.falls v hv x
  unfold dip; linarith

/-- What the bound adds up to over all later volumes is finite, because the power is more than one half. -/
theorem adds (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) :
    HasDerivAt (fun t => -(M * a ^ q) ^ 2 / (2 * q - 1) * t ^ (1 - 2 * q)) (top q M a v ^ 2) v := by
  have v0 := h.a0.trans_le hv
  have q1 : (2 * q - 1) ≠ 0 := by have := h.q0; intro; linarith
  refine ((power (p := 1 - 2 * q) v0).const_mul _).congr_deriv ?_
  rw [top_eq h hv, mul_pow _ (v ^ (-q)), ← Real.rpow_natCast (v ^ (-q)), ← Real.rpow_mul v0.le]
  have : v ^ (1 - 2 * q) = v * v ^ (-q * ((2 : ℕ) : ℝ)) := by
    rw [show (1 - 2 * q : ℝ) = 1 + -q * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add v0, Real.rpow_one]
  rw [this]
  field_simp
  ring

end Sinks

#print axioms Sinks.form_le
#print axioms Sinks.acts
#print axioms Sinks.act_le
#print axioms Sinks.adds
#print axioms Sinks.dip_rate
#print axioms Sinks.rises_little
