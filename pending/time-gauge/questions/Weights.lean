import Bump
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Smooth weights on the line, and a fact about energies. Let `N χ` be a number that depends on a weight `χ` in a linear way, such as the energy that a wave has without quantum theory, where `χ` is the square of its slope. A wave that is zero far away on both sides has a slope whose mean value is zero. So we are only told that `N (g ^ 2)` is not negative if the mean value of `g` is zero. It is shown that `N χ` is then not negative for any weight `χ ≥ 0`. -/
namespace Weights
open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The smooth functions on the line that are zero outside a bounded part. -/
def Weight : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c f h := ⟨(contDiff_const.mul h.1 : ContDiff ℝ ∞ fun x => c * f x), (h.2.mul_left : HasCompactSupport ((fun _ => c) * f))⟩

theorem mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : g ∈ Weight) : (fun x => f x * g x) ∈ Weight := ⟨hf.mul hg.1, hg.2.mul_left⟩

theorem plus {f g : ℝ → ℝ} (a b : ℝ) (hf : f ∈ Weight) (hg : g ∈ Weight) : (fun x => a * f x + b * g x) ∈ Weight := Weight.add_mem (Weight.smul_mem a hf) (Weight.smul_mem b hg)

theorem integrable {f g : ℝ → ℝ} (hf : Continuous f) (hg : g ∈ Weight) : Integrable fun x => f x * g x := (hf.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.mul_left

theorem integrable' {g : ℝ → ℝ} (hg : g ∈ Weight) : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2

/-- Outside some stretch a weight is zero. -/
theorem out {f : ℝ → ℝ} (hf : f ∈ Weight) : ∃ L, 0 < L ∧ ∀ x, L ≤ |x| → f x = 0 := by
  obtain ⟨r, hr⟩ := hf.2.isCompact.isBounded.subset_closedBall 0
  refine ⟨|r| + 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hr h
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  linarith [le_abs_self r]

theorem slope {f : ℝ → ℝ} (hf : f ∈ Weight) : deriv f ∈ Weight := ⟨(contDiff_infty_iff_deriv.mp hf.1).2, by
  obtain ⟨L, _, hL⟩ := out hf
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) L) fun x hx => ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hx
  have : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hL y hy.le
  rw [this.deriv_eq, deriv_const]⟩

theorem bound {f : ℝ → ℝ} (hf : f ∈ Weight) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

theorem step_nonneg (x : ℝ) : 0 ≤ Bump.step x := div_nonneg (Bump.flat_nonneg _) (Bump.step_den x).le

theorem step_le_one (x : ℝ) : Bump.step x ≤ 1 := (div_le_one (Bump.step_den x)).mpr (le_add_of_nonneg_right (Bump.flat_nonneg _))

/-- One from `a` to `b`, zero below `a - η` and above `b + η`. -/
noncomputable def plat (a b η x : ℝ) : ℝ := Bump.step ((b + η - x) / η) * Bump.step ((x - (a - η)) / η)

variable {a b η x : ℝ}

theorem plat_nonneg : 0 ≤ plat a b η x := mul_nonneg (step_nonneg _) (step_nonneg _)

theorem plat_le_one : plat a b η x ≤ 1 := mul_le_one₀ (step_le_one _) (step_nonneg _) (step_le_one _)

theorem plat_one (h : 0 < η) (l : a ≤ x) (r : x ≤ b) : plat a b η x = 1 := by
  unfold plat
  rw [Bump.step_one (by rw [le_div_iff₀ h]; linarith), Bump.step_one (by rw [le_div_iff₀ h]; linarith), mul_one]

theorem plat_left (h : 0 < η) (l : x ≤ a - η) : plat a b η x = 0 := by
  unfold plat
  rw [Bump.step_zero (x := (x - (a - η)) / η) (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le), mul_zero]

theorem plat_right (h : 0 < η) (l : b + η ≤ x) : plat a b η x = 0 := by
  unfold plat
  rw [Bump.step_zero (x := (b + η - x) / η) (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le), zero_mul]

theorem plat_smooth : ContDiff ℝ ∞ (plat a b η) :=
  (Bump.step_smooth.comp ((contDiff_const.sub contDiff_id).div_const _)).mul (Bump.step_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem plat_mem (h : 0 < η) : plat a b η ∈ Weight := ⟨plat_smooth, HasCompactSupport.intro (isCompact_Icc (a := a - η) (b := b + η)) fun x hx => by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  exact hx.elim (fun k => plat_left h k.le) fun k => plat_right h k.le⟩

/-- A weight on a given stretch with the total one. -/
theorem unit (h : a < b) : ∃ ρ ∈ Weight, (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧ ∀ x, (x ≤ a ∨ b ≤ x) → ρ x = 0 := by
  have p : 0 < (b - a) / 2 := by linarith
  have mem := plat_mem (a := (a + b) / 2) (b := (a + b) / 2) p
  have pos : 0 < ∫ x, plat ((a + b) / 2) ((a + b) / 2) ((b - a) / 2) x := mem.1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (a + b) / 2) mem.2 (fun _ => plat_nonneg) (by rw [plat_one p le_rfl le_rfl]; exact one_ne_zero)
  refine ⟨fun x => (∫ x, plat ((a + b) / 2) ((a + b) / 2) ((b - a) / 2) x)⁻¹ * plat ((a + b) / 2) ((a + b) / 2) ((b - a) / 2) x, mul contDiff_const mem, fun x => mul_nonneg (inv_nonneg.mpr pos.le) plat_nonneg, by rw [integral_const_mul, inv_mul_cancel₀ pos.ne'], fun x hx => ?_⟩
  show _ * plat _ _ _ x = 0
  rcases hx with hx | hx
  · rw [plat_left p (by linarith), mul_zero]
  · rw [plat_right p (by linarith), mul_zero]

/-- A weight whose total is zero is the slope of a weight. -/
theorem primitive {g : ℝ → ℝ} (hg : g ∈ Weight) (z : ∫ x, g x = 0) : ∃ h ∈ Weight, deriv h = g := by
  obtain ⟨L, L0, hL⟩ := out hg
  have d : ∀ x, HasDerivAt (fun x => ∫ t in (-L)..x, g t) (g x) x := fun x => (hg.1.continuous.integral_hasStrictDerivAt (-L) x).hasDerivAt
  have e : deriv (fun x => ∫ t in (-L)..x, g t) = g := funext fun x => (d x).deriv
  refine ⟨_, ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (d x).differentiableAt, by rw [e]; exact hg.1⟩, HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun x hx => ?_⟩, e⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero, neg_zero]
    rw [uIcc_of_le hx.le] at ht
    exact hL t (le_abs'.mpr (Or.inl ht.2))
  · rw [intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_, z]
    by_contra no
    refine ht (hL t ?_)
    rw [mem_Ioc, not_and_or, not_lt, not_le] at no
    exact le_abs'.mpr (no.imp id fun k => (hx.trans k).le)

variable {N : (ℝ → ℝ) → ℝ}

/-- `N` is linear, and it is not negative for the square of a weight whose total is zero. -/
structure Energy (N : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ (a b : ℝ), ∀ f ∈ Weight, ∀ g ∈ Weight, N (fun x => a * f x + b * g x) = a * N f + b * N g
  square : ∀ g ∈ Weight, ∫ x, g x = 0 → 0 ≤ N fun x => g x * g x

namespace Energy
variable (e : Energy N)
include e

/-- Two waves on separate stretches. -/
theorem apart {f g : ℝ → ℝ} (hf : f ∈ Weight) (hg : g ∈ Weight) (z : ∀ x, f x * g x = 0) (a b : ℝ) :
    N (fun x => (a * f x + b * g x) * (a * f x + b * g x)) = a ^ 2 * N (fun x => f x * f x) + b ^ 2 * N fun x => g x * g x := by
  rw [← e.add _ _ _ (mul hf.1 hf) _ (mul hg.1 hg)]
  congr 1
  funext x
  linear_combination 2 * a * b * z x

/-- The energy is not negative on two separate stretches. -/
theorem pair {f g : ℝ → ℝ} (hf : f ∈ Weight) (hg : g ∈ Weight) (z : ∀ x, f x * g x = 0) (n : N (fun x => f x * f x) < 0) : 0 ≤ N fun x => g x * g x := by
  by_contra no
  push_neg at no
  have mf : ∫ x, f x ≠ 0 := fun k => absurd (e.square f hf k) n.not_ge
  have := e.square _ (plus (∫ x, g x) (-∫ x, f x) hf hg) (by
    rw [integral_add ((integrable' hf).const_mul _) ((integrable' hg).const_mul _), integral_const_mul, integral_const_mul]; ring)
  rw [e.apart hf hg z] at this
  have h₁ : (∫ x, g x) ^ 2 * N (fun x => f x * f x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) n.le
  have h₂ : (-∫ x, f x) ^ 2 * N (fun x => g x * g x) < 0 := mul_neg_of_pos_of_neg (by rw [neg_sq]; positivity) no
  linarith

/-- If the energy is negative for some wave, there is one point, such that it is not negative for the waves that keep away from this point. -/
theorem point {f : ℝ → ℝ} (hf : f ∈ Weight) (n : N (fun x => f x * f x) < 0) : ∃ u, ∀ w > 0, ∀ k ∈ Weight, (∀ x, |x - u| < w → k x = 0) → 0 ≤ N fun x => k x * k x := by
  obtain ⟨L, L0, hL⟩ := out hf
  let S : Set ℝ := {y | ∀ k ∈ Weight, (∀ x, y ≤ x → k x = 0) → 0 ≤ N fun x => k x * k x}
  have some : S.Nonempty := ⟨-L, fun k hk z => e.pair hf hk (fun x => by
    rcases le_total (-L) x with l | l
    · rw [z x l, mul_zero]
    · rw [hL x (le_abs'.mpr (Or.inl l)), zero_mul]) n⟩
  have bdd : BddAbove S := ⟨L, fun y hy => by
    by_contra no
    push_neg at no
    exact absurd (hy f hf fun x hx => hL x (le_abs'.mpr (Or.inr (no.le.trans hx)))) n.not_ge⟩
  refine ⟨sSup S, fun w w0 k hk z => ?_⟩
  let c : ℝ → ℝ := fun x => Bump.step ((x - (sSup S - w)) / (2 * w))
  have cs : ContDiff ℝ ∞ c := Bump.step_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)
  have c0 : ∀ x, x ≤ sSup S - w → c x = 0 := fun x hx => Bump.step_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have c1 : ∀ x, sSup S + w ≤ x → c x = 1 := fun x hx => Bump.step_one (by rw [le_div_iff₀ (by linarith)]; linarith)
  have cases : ∀ x, x ≤ sSup S - w ∨ k x = 0 ∨ sSup S + w ≤ x := fun x => by
    by_cases h : |x - sSup S| < w
    · exact Or.inr (Or.inl (z x h))
    · rcases le_abs'.mp (not_lt.mp h) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (by linarith))
  have hl : (fun x => (1 - c x) * k x) ∈ Weight := mul (contDiff_const.sub cs) hk
  have hr : (fun x => c x * k x) ∈ Weight := mul cs hk
  have split := e.apart hl hr (fun x => by
    rcases cases x with h | h | h
    · rw [c0 x h]; ring
    · rw [h]; ring
    · rw [c1 x h]; ring) 1 1
  have same : (fun x => k x * k x) = fun x => (1 * ((1 - c x) * k x) + 1 * (c x * k x)) * (1 * ((1 - c x) * k x) + 1 * (c x * k x)) := by funext x; ring
  rw [same, split]
  obtain ⟨y, hy, ly⟩ := exists_lt_of_lt_csSup some (show sSup S - w < sSup S by linarith)
  have left : 0 ≤ N fun x => (1 - c x) * k x * ((1 - c x) * k x) := hy _ hl fun x hx => by
    show (1 - c x) * k x = 0
    rcases cases x with h | h | h
    · linarith
    · rw [h, mul_zero]
    · rw [c1 x h, sub_self, zero_mul]
  have right : 0 ≤ N fun x => c x * k x * (c x * k x) := by
    have bad : sSup S + w ∉ S := fun h => by linarith [le_csSup bdd h]
    simp only [S, mem_setOf_eq, not_forall, not_le] at bad
    obtain ⟨k', hk', z', n'⟩ := bad
    refine e.pair hk' hr (fun x => ?_) n'
    rcases cases x with h | h | h
    · rw [c0 x h]; ring
    · rw [h]; ring
    · rw [z' x h, zero_mul]
  linarith

/-- The energy is not negative for the square of any weight. -/
theorem squares {g : ℝ → ℝ} (hg : g ∈ Weight) : 0 ≤ N fun x => g x * g x := by
  by_contra no
  push_neg at no
  obtain ⟨u, hu⟩ := e.point hg no
  obtain ⟨C, C0, hC⟩ := bound hg
  obtain ⟨κ, hκ, _, κ1, κo⟩ := unit (show u + 2 < u + 3 by linarith)
  set q := N fun x => κ x * κ x with hq
  set A := N fun x => g x * g x with hA
  obtain ⟨w, w0, w1, hw⟩ : ∃ w, 0 < w ∧ w ≤ 1 ∧ (4 * C) ^ 2 * |q| * w < -A := by
    refine ⟨min 1 (-A / ((4 * C) ^ 2 * |q| + 1)), lt_min one_pos (div_pos (by linarith) (by positivity)), min_le_left _ _, ?_⟩
    have := min_le_right 1 (-A / ((4 * C) ^ 2 * |q| + 1))
    have p : 0 < min 1 (-A / ((4 * C) ^ 2 * |q| + 1)) := lt_min one_pos (div_pos (by linarith) (by positivity))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  let b : ℝ → ℝ := fun x => Real.pi / 2 * plat (u - w) (u + w) w x
  have bs : ContDiff ℝ ∞ b := contDiff_const.mul plat_smooth
  have near : (fun x => Real.sin (b x) * g x) ∈ Weight := mul (Real.contDiff_sin.comp bs) hg
  have far : (fun x => Real.cos (b x) * g x) ∈ Weight := mul (Real.contDiff_cos.comp bs) hg
  have zero : ∀ x, 2 * w ≤ |x - u| → Real.sin (b x) * g x = 0 := fun x hx => by
    have : plat (u - w) (u + w) w x = 0 := by
      rcases le_abs'.mp hx with h | h
      · exact plat_left w0 (by linarith)
      · exact plat_right w0 (by linarith)
    simp only [b, this, mul_zero, Real.sin_zero, zero_mul]
  have split : A = N (fun x => Real.sin (b x) * g x * (Real.sin (b x) * g x)) + N fun x => Real.cos (b x) * g x * (Real.cos (b x) * g x) := by
    have := e.add 1 1 _ (mul near.1 near) _ (mul far.1 far)
    rw [one_mul, one_mul] at this
    rw [← this, hA]
    congr 1
    funext x
    linear_combination (-(g x * g x)) * Real.sin_sq_add_cos_sq (b x)
  have away : 0 ≤ N fun x => Real.cos (b x) * g x * (Real.cos (b x) * g x) := hu w w0 _ far fun x hx => by
    show Real.cos (b x) * g x = 0
    have : plat (u - w) (u + w) w x = 1 := plat_one w0 (by linarith [(abs_lt.mp hx).1]) (by linarith [(abs_lt.mp hx).2])
    simp only [b, this, mul_one, Real.cos_pi_div_two, zero_mul]
  set m := ∫ x, Real.sin (b x) * g x with hm
  have small : |m| ≤ 4 * C * w := by
    have : m = ∫ x in Icc (u - 2 * w) (u + 2 * w), Real.sin (b x) * g x := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => zero x (by
      by_contra no
      exact hx ⟨by linarith [(abs_lt.mp (not_le.mp no)).1], by linarith [(abs_lt.mp (not_le.mp no)).2]⟩)).symm
    rw [this]
    have small : ‖∫ x in Icc (u - 2 * w) (u + 2 * w), Real.sin (b x) * g x‖ ≤ C * volume.real (Icc (u - 2 * w) (u + 2 * w)) := norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun x _ => ?_
    · refine small.trans (le_of_eq ?_)
      rw [Real.volume_real_Icc_of_le (show u - 2 * w ≤ u + 2 * w by linarith)]; ring
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Real.sin (b x)| * |g x| ≤ 1 * C := mul_le_mul (Real.abs_sin_le_one _) (hC x) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
  have pos := e.square _ (plus 1 (-m) near hκ) (by
    rw [integral_add ((integrable' near).const_mul _) ((integrable' hκ).const_mul _), integral_const_mul, integral_const_mul, κ1, ← hm]; ring)
  rw [e.apart near hκ (fun x => by
    rcases le_or_gt (2 * w) |x - u| with h | h
    · rw [zero x h, zero_mul]
    · rw [κo x (Or.inl (by linarith [(abs_lt.mp h).2])), mul_zero])] at pos
  rw [← hq, neg_sq] at pos
  have h₁ : m ^ 2 * q ≤ (4 * C) ^ 2 * |q| * w := by
    have : m ^ 2 ≤ (4 * C * w) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp small).1]) (abs_le.mp small).2
    calc m ^ 2 * q ≤ m ^ 2 * |q| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ (4 * C * w) ^ 2 * |q| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = (4 * C) ^ 2 * |q| * (w * w) := by ring
      _ ≤ (4 * C) ^ 2 * |q| * w := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  linarith

/-- **An energy that is not negative for the waves is not negative anywhere.** -/
theorem whole {χ : ℝ → ℝ} (hχ : χ ∈ Weight) (p : ∀ x, 0 ≤ χ x) : 0 ≤ N χ := by
  obtain ⟨L, L0, hL⟩ := out hχ
  have hθ := plat_mem (a := -L) (b := L) one_pos
  have key : ∀ δ > 0, 0 ≤ N χ + δ * N fun x => plat (-L) L 1 x * plat (-L) L 1 x := fun δ δ0 => by
    have hr : (fun x => Real.sqrt (χ x + δ) * plat (-L) L 1 x) ∈ Weight := mul ((hχ.1.add contDiff_const).sqrt fun x => by linarith [p x]) hθ
    have := e.squares hr
    have same : (fun x => Real.sqrt (χ x + δ) * plat (-L) L 1 x * (Real.sqrt (χ x + δ) * plat (-L) L 1 x)) = fun x => 1 * χ x + δ * (plat (-L) L 1 x * plat (-L) L 1 x) := by
      funext x
      have sq := Real.mul_self_sqrt (show 0 ≤ χ x + δ by linarith [p x])
      by_cases h : L ≤ |x|
      · rw [hL x h] at sq ⊢
        linear_combination (plat (-L) L 1 x * plat (-L) L 1 x) * sq
      · push_neg at h
        rw [plat_one one_pos (by linarith [(abs_lt.mp h).1]) (abs_lt.mp h).2.le]
        linear_combination sq
    rw [same, e.add _ _ _ hχ _ (mul hθ.1 hθ), one_mul] at this
    exact this
  by_contra no
  push_neg at no
  set q := N fun x => plat (-L) L 1 x * plat (-L) L 1 x
  have := key (-N χ / (2 * (|q| + 1))) (div_pos (by linarith) (by positivity))
  have h₁ : -N χ / (2 * (|q| + 1)) * q ≤ -N χ / 2 := by
    calc _ ≤ -N χ / (2 * (|q| + 1)) * (|q| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self q]) (div_nonneg (by linarith) (by positivity))
      _ = -N χ / 2 := by field_simp
  linarith

end Energy

#print axioms unit
#print axioms primitive
#print axioms Energy.whole
end Weights
