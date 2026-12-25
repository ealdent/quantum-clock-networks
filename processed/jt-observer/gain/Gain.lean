import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Gain spread in an uncapped logarithmic clock. The mathematical variables
   of the trigonometric theorem are a centered dimensionless kick X and the
   angle t whose cosine is the retained visibility. -/
noncomputable section
open Set Real MeasureTheory
namespace JTGain

theorem ratio {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2) (hy : x ≤ y) :
    x * sin y ≤ y * sin x := by
  rcases lt_or_ge (π/2) y with h | h
  · have u : x ≤ π/2 * sin x := by
      have u := mul_le_sin hx hx'
      have hp := Real.pi_pos
      field_simp at u
      linarith
    exact (mul_le_of_le_one_right hx (sin_le_one y)).trans
      (u.trans (mul_le_mul_of_nonneg_right h.le (sin_nonneg_of_nonneg_of_le_pi hx
        (hx'.trans (half_le_self pi_pos.le)))))
  rcases (hx.trans hy).eq_or_lt with z | z
  · subst y
    simp
  have a : 0 ≤ x/y := div_nonneg hx z.le
  have b : x/y ≤ 1 := (div_le_one z).mpr hy
  have v := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show y ∈ Icc 0 π from ⟨z.le, h.trans (half_le_self pi_pos.le)⟩)
    (sub_nonneg.mpr b) a (sub_add_cancel 1 (x/y))
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ z.ne'] at v
  rw [div_mul_eq_mul_div, div_le_iff₀ z, mul_comm (sin x)] at v
  exact v

def support (t x : ℝ) := sin t * (x^2 - t^2) + 2*t*(cos x - cos t)

theorem slope (t x : ℝ) :
    HasDerivAt (support t) (2*(x*sin t-t*sin x)) x := by
  have v := ((((hasDerivAt_id' x).pow 2).sub_const (t^2)).const_mul (sin t)).add
    (((hasDerivAt_cos x).sub_const (cos t)).const_mul (2*t))
  convert v using 1
  ring

theorem tangent (t x : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    0 ≤ support t x := by
  have hv : support t |x| = support t x := by simp [support, sq_abs]
  have hz : support t t = 0 := by simp [support]
  rw [← hv, ← hz]
  have diff : Differentiable ℝ (support t) := fun y => (slope t y).differentiableAt
  rcases le_total |x| t with he | he
  · have hmono : AntitoneOn (support t) (Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) diff.continuous.continuousOn
        diff.differentiableOn
      intro y hy
      replace hy := interior_subset hy
      rw [(slope t y).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (ratio hy.1 (hy.2.trans ht') hy.2))
    exact hmono ⟨abs_nonneg x, he⟩ ⟨ht, le_rfl⟩ he
  · have hmono : MonotoneOn (support t) (Ici t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici t) diff.continuous.continuousOn
        diff.differentiableOn
      intro y hy
      rw [(slope t y).deriv]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (ratio ht ht' (interior_subset hy)))
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr he) he

/-- The expectation of the centered cosine is bounded by the visibility.
    The law need not have a density or even be supported on a countable set. -/
theorem spread {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (X : α → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ π/2)
    (hx : Integrable (fun a => (X a)^2) μ) (hc : Integrable (fun a => cos (X a)) μ)
    (vis : (∫ a, cos (X a) ∂μ) ≤ cos t) :
    t^2 ≤ ∫ a, (X a)^2 ∂μ := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [zero_pow (by norm_num : 2 ≠ 0)]
    exact integral_nonneg fun a => sq_nonneg (X a)
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])
  have hb : 0 ≤ ∫ a, sin t * ((X a)^2 - t^2) + 2*t*(cos (X a) - cos t) ∂μ :=
    integral_nonneg fun a => tangent t (X a) ht ht'
  have hi : Integrable (fun a => (X a)^2 - t^2) μ := hx.sub (integrable_const _)
  have hj : Integrable (fun a => cos (X a) - cos t) μ := hc.sub (integrable_const _)
  rw [integral_add (hi.const_mul _) (hj.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hx (integrable_const _),
      integral_sub hc (integrable_const _)] at hb
  simp [integral_const, Measure.real] at hb
  have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t by positivity) (sub_nonpos.mpr vis)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hs
  linarith only [hb, hneg]


/-- Integrate the positive square of the derivative of a branch plus a
    scalar multiple of its estimation error. p is the branch density,
    D its derivative, and h the centered derivative norm squared. -/
theorem one_record (p D h : ℝ → ℝ) (m c l r : ℝ)
    (hl : l ≤ r) (pl : p l = 0) (pr : p r = 0)
    (hp : ∀ x ∈ uIcc l r, HasDerivAt p (D x) x)
    (norm : IntervalIntegrable p volume l r)
    (hd : IntervalIntegrable (fun x => (x-m)*D x) volume l r)
    (he : IntervalIntegrable (fun x => (x-m)^2*p x) volume l r)
    (hh : IntervalIntegrable h volume l r)
    (pos : ∀ x u : ℝ, 0 ≤ u^2 * p x + u * D x + h x) :
    0 ≤ c^2 * (∫ x in l..r, (x-m)^2 * p x) - c * (∫ x in l..r, p x) +
      (∫ x in l..r, h x) := by
  have hr : ∀ x ∈ uIcc l r, HasDerivAt (fun x => (x-m)*p x) (p x + (x-m)*D x) x := by
    intro x hx
    simpa only [one_mul] using ((hasDerivAt_id' x).sub_const m).mul (hp x hx)
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt hr (norm.add hd)
  rw [intervalIntegral.integral_add norm hd, pl, pr, mul_zero, mul_zero, sub_zero] at hu
  have k : 0 ≤ ∫ x in l..r, c^2 * ((x-m)^2 * p x) + c * ((x-m)*D x) + h x := by
    apply intervalIntegral.integral_nonneg hl
    intro x _
    linarith only [pos x (c*(x-m))]
  have hi2 : IntervalIntegrable (fun x => c^2 * ((x-m)^2 * p x) + c * ((x-m)*D x)) volume l r :=
    (he.const_mul _).add (hd.const_mul _)
  rw [intervalIntegral.integral_add hi2 hh,
    intervalIntegral.integral_add (he.const_mul _) (hd.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at k
  linarith only [k, congrArg (fun t : ℝ => c*t) hu]

theorem aggregate {J : Type*} [Fintype J] (m e a : J → ℝ)
    (normal : ∑ j, m j = 1)
    (law : ∀ j c, 0 ≤ c^2 * e j - c*m j + a j) :
    1 ≤ 4*(∑ j, e j)*(∑ j, a j) := by
  have h : ∀ c : ℝ, 0 ≤ c^2*(∑ j, e j) - c + ∑ j, a j := by
    intro c
    have d := Finset.sum_nonneg (s := Finset.univ) (fun j _ => law j c)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      normal, mul_one] at d
    exact d
  have hpos : 0 < ∑ j, e j := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((∑ j, a j) + 1)) hn
    linarith only [hneg, h ((∑ j, a j) + 1)]
  have v := h (1/(2*(∑ j, e j)))
  field_simp at v
  linarith only [v]

/-- One complex coordinate of a conditional amplitude and its centered
    derivative, split into real and imaginary parts. The imaginary phase
    subtraction cancels out of the derivative of the density. -/
theorem component (x y dx dy k u : ℝ) :
    0 ≤ u^2*(x^2+y^2) + u*(2*x*dx+2*y*dy) +
        ((dx-k*y)^2 + (dy+k*x)^2) := by
  linarith only [sq_nonneg (dx-k*y+u*x), sq_nonneg (dy+k*x+u*y)]

/-- For two square-root densities separated by a shift a, their overlap
    B times each residual mean is controlled by the centered complement.
    This last reduction permits arbitrary (even non-smooth) record laws. -/
theorem shift (a B E u v : ℝ)
    (hu : u^2 ≤ E*(1-B^2)) (hv : v^2 ≤ E*(1-B^2))
    (balance : a*B = u-v) :
    B^2 * (4*E+a^2) ≤ 4*E := by
  have h : (a*B)^2 = (u-v)^2 := congrArg (fun x : ℝ => x^2) balance
  have hbound : (u-v)^2 ≤ 4*E*(1-B^2) := by
    linarith only [hu,hv,sq_nonneg (u+v)]
  rw [← h] at hbound
  linarith only [hbound]

#print axioms ratio
#print axioms slope
#print axioms tangent
#print axioms spread
#print axioms one_record
#print axioms aggregate
#print axioms component
#print axioms shift
end JTGain
