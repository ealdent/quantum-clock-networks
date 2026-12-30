import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scalar trace-exponential bound for exchange across an energy gap.
An ODE argument avoids any exchange of the order of infinite sums. -/
namespace ModularTime.Coordination
open Real Set
noncomputable section

private theorem increase {a b : ℝ} {f : ℝ → ℝ} (ab : a ≤ b)
    (h : ∀ x : ℝ, a ≤ x → ∃ d, 0 ≤ d ∧ HasDerivAt f d x) : f a ≤ f b := by
  have p : ∀ x ∈ Ici a, DifferentiableAt ℝ f x := by
    intro x hx
    obtain ⟨d, -, hd⟩ := h x hx
    exact hd.differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x hx => (p _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (p _ (interior_subset hx)).differentiableWithinAt)
    _ (mem_Ici.mpr le_rfl) (mem_Ici.mpr ab) ab
  intro x hx
  obtain ⟨d, pos, hd⟩ := h x (interior_subset hx)
  rw [hd.deriv]
  exact pos

private theorem first {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * cosh t - sinh t := by
  let f := fun x : ℝ => x * cosh x - sinh x
  have v : f 0 ≤ f t := by
    apply increase ht
    intro x hx
    refine ⟨_, ?_, ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)⟩
    nlinarith [mul_nonneg hx (sinh_nonneg_iff.mpr hx)]
  simpa [f] using v

theorem half {t : ℝ} (ht : 0 < t) : sinh t/t ≤ (cosh t+1)/2 := by
  have v := mul_nonneg (first (half_pos ht).le) (cosh_pos (t/2)).le
  rw [div_le_iff₀ ht]
  conv_lhs => rw [← add_halves t, sinh_add]
  conv_rhs => lhs; lhs; lhs; rw [← add_halves t, cosh_add]
  nlinarith [congrArg (fun y => t*y) (cosh_sq_sub_sinh_sq (t/2))]

private theorem second {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t^2 * sinh t - 3 * (t * cosh t - sinh t) := by
  let f := fun x : ℝ => x^2 * sinh x - 3 * (x * cosh x - sinh x)
  have v : f 0 ≤ f t := by
    apply increase ht
    intro x hx
    have h := hasDerivAt_id' x
    refine ⟨_, ?_, ((h.pow 2).mul (hasDerivAt_sinh x)).sub
      (((h.mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).const_mul 3)⟩
    norm_num
    nlinarith [mul_nonneg hx (first hx)]
  simpa [f] using v

private def source (t : ℝ) := (t * cosh t - sinh t) / t^3

private theorem source_le {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    source t ≤ source u := by
  apply increase hu
  intro x hx
  have p := ht.trans_le hx
  have h := hasDerivAt_id' x
  refine ⟨_, ?_, ((h.mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).div
    (h.pow 3) (by positivity)⟩
  apply div_nonneg _ (sq_nonneg _)
  norm_num
  nlinarith [mul_nonneg (sq_nonneg x) (second p.le)]

private def radius (t x : ℝ) := √(t^2+x^2)

private theorem rp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < radius t x := by unfold radius; positivity

private theorem rs (t x : ℝ) : (radius t x)^2 = t^2+x^2 :=
  sq_sqrt (by positivity)

private theorem rd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (radius t) (x / radius t x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add (t^2)).sqrt
    (by change t^2+x^2 ≠ 0; positivity)
  convert h using 1
  unfold radius
  norm_num
  ring

private def z (t x : ℝ) := cosh (radius t x)
private def s (t x : ℝ) := sinh (radius t x) * (x / radius t x)

private theorem zd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (z t) (s t x) x := (rd ht x).cosh

set_option maxHeartbeats 500000 in
private theorem sd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (s t) (z t x - t^2 * source (radius t x)) x := by
  have h := rd ht x
  have p := rp ht x
  convert h.sinh.mul ((hasDerivAt_id' x).div h p.ne') using 1
  unfold z source
  simp only [Pi.div_apply]
  field_simp
  linear_combination (radius t x * cosh (radius t x) - sinh (radius t x)) * rs t x

/-- The constant term is the value at zero of z minus its second derivative. -/
private def k (t : ℝ) := cosh t - sinh t/t

private theorem energy {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ (z t x - k t) * sinh x - s t x * cosh x := by
  let f := fun y : ℝ => (z t y - k t) * sinh y - s t y * cosh y
  have v : f 0 ≤ f x := by
    apply increase hx
    intro y _
    have p := rp ht y
    have h : k t ≤ t^2 * source (radius t y) := by
      have a : t ≤ radius t y := by nlinarith [rs t y, sq_nonneg y]
      convert mul_le_mul_of_nonneg_left (source_le ht a) (sq_nonneg t) using 1
      unfold k source
      field_simp
    refine ⟨_, ?_, (((zd ht y).sub_const (k t)).mul (hasDerivAt_sinh y)).sub
      ((sd ht y).mul (hasDerivAt_cosh y))⟩
    nlinarith [mul_le_mul_of_nonneg_right h (cosh_pos y).le]
  simpa [f,s] using v

theorem partition {t : ℝ} (ht : 0 < t) (L : ℝ) :
    cosh √(t^2+L^2) ≤ cosh t+(sinh t/t)*(cosh L-1) := by
  let f := fun x => (k t - z t x)/cosh x
  have v : f 0 ≤ f |L| := by
    apply increase (abs_nonneg L)
    intro y hy
    refine ⟨_, ?_, ((zd ht y).const_sub (k t)).div (hasDerivAt_cosh y) (cosh_pos y).ne'⟩
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [energy ht hy]
  simp only [f,z,radius,sq_abs,cosh_abs,zero_pow (by decide : 2 ≠ 0),add_zero,
    sqrt_sq ht.le,cosh_zero,div_one,k] at v
  rw [le_div_iff₀ (cosh_pos L)] at v
  linarith

end
end ModularTime.Coordination
