import Weights
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/- Time goes forward for a wave at every place. The waves move along a line. At the time `t` the point `x` of the line shows the part `ψ t x` of the wave, so that a wave `f` looks like `f ∘ ψ t`. We are only told how the overlap of a moved wave with the slope of another wave changes, and that this change has the right sign if both are the same wave. This is the energy without quantum theory. It is shown that `ψ t x` then never goes up at any point `x`. For light that moves to the left this says that no part of the wave ever moves to the right. Nothing is assumed about how `ψ` depends on the time. -/
namespace Passing
open Set Filter Topology MeasureTheory Weights
open scoped ContDiff

/-- At the time `s` the overlaps change at a rate, and the rate has the sign of an energy. -/
structure Passes (ψ : ℝ → ℝ ≃o ℝ) (s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (ψ s)
  back : ContDiff ℝ ∞ (ψ s).symm
  rate : ∀ f ∈ Weight, ∀ k ∈ Weight, ∃ d, HasDerivAt (fun t => ∫ x, f (ψ t x) * deriv k x) d s ∧ ((∀ x, k x = f (ψ s x)) → d ≤ 0)

variable {ψ : ℝ → ℝ ≃o ℝ} {s : ℝ}

theorem cont (t : ℝ) : Continuous (ψ t) := (ψ t).continuous

/-- A wave stays a wave after a smooth change of the names of the points. -/
theorem carried {f : ℝ → ℝ} (hf : f ∈ Weight) {g : ℝ ≃o ℝ} (hg : ContDiff ℝ ∞ g) : (fun x => f (g x)) ∈ Weight :=
  ⟨hf.1.comp hg, hf.2.comp_homeomorph g.toHomeomorph⟩

namespace Passes
variable (p : Passes ψ s)
include p

theorem up (x : ℝ) : 0 < deriv (ψ s) x := by
  have d : HasDerivAt (ψ s) (deriv (ψ s) x) x := ((p.smooth.differentiable (by simp)) x).hasDerivAt
  have d' : HasDerivAt (ψ s).symm (deriv (ψ s).symm (ψ s x)) (ψ s x) := ((p.back.differentiable (by simp)) _).hasDerivAt
  have c := d'.comp x d
  have e : ((ψ s).symm ∘ ψ s) = id := funext fun x => (ψ s).symm_apply_apply x
  rw [e] at c
  have one := c.unique (hasDerivAt_id x)
  have n : 0 ≤ deriv (ψ s) x := (ψ s).monotone.deriv_nonneg
  exact lt_of_le_of_ne n fun h => by rw [← h, mul_zero] at one; exact zero_ne_one one

/-- The points of a stretch do not all jump away from it. -/
theorem touch {a b η : ℝ} (l : a < b) (hη : 0 < η) : ∀ᶠ t in 𝓝 s, ∃ y, a ≤ y ∧ y ≤ b ∧ ψ s a - η ≤ ψ t y ∧ ψ t y ≤ ψ s b + η := by
  obtain ⟨ρ, hρ, ρ0, ρ1, ρo⟩ := unit l
  obtain ⟨c, hc⟩ := (ψ s).surjective (ψ s b + η)
  obtain ⟨κ, hκ, κ0, κ1, κo⟩ := unit (show c < c + 1 by linarith)
  obtain ⟨k, hk, ek⟩ := primitive (plus 1 (-1) hρ hκ) (by
    rw [integral_add ((integrable' hρ).const_mul _) ((integrable' hκ).const_mul _), integral_const_mul, integral_const_mul, ρ1, κ1]; norm_num)
  have hf := plat_mem (a := ψ s a) (b := ψ s b) hη
  obtain ⟨d, hd, _⟩ := p.rate _ hf k hk
  rw [ek] at hd
  have split : ∀ t, ∫ x, plat (ψ s a) (ψ s b) η (ψ t x) * (1 * ρ x + -1 * κ x) = (∫ x, plat (ψ s a) (ψ s b) η (ψ t x) * ρ x) - ∫ x, plat (ψ s a) (ψ s b) η (ψ t x) * κ x := fun t => by
    have i₁ : Integrable fun x => plat (ψ s a) (ψ s b) η (ψ t x) * ρ x := integrable (hf.1.continuous.comp (cont t)) hρ
    have i₂ : Integrable fun x => plat (ψ s a) (ψ s b) η (ψ t x) * κ x := integrable (hf.1.continuous.comp (cont t)) hκ
    rw [← integral_sub i₁ i₂]
    exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _; ring)
  have now : ∫ x, plat (ψ s a) (ψ s b) η (ψ s x) * (1 * ρ x + -1 * κ x) = 1 := by
    rw [split]
    have h₁ : (fun x => plat (ψ s a) (ψ s b) η (ψ s x) * ρ x) = ρ := funext fun x => by
      by_cases h : x ≤ a ∨ b ≤ x
      · rw [ρo x h, mul_zero]
      · push_neg at h
        rw [plat_one hη ((ψ s).monotone h.1.le) ((ψ s).monotone h.2.le), one_mul]
    have h₂ : (fun x => plat (ψ s a) (ψ s b) η (ψ s x) * κ x) = fun _ => 0 := funext fun x => by
      by_cases h : x ≤ c
      · rw [κo x (Or.inl h), mul_zero]
      · push_neg at h
        rw [plat_right hη (by rw [← hc]; exact (ψ s).monotone h.le), zero_mul]
    rw [h₁, h₂, ρ1, integral_zero, sub_zero]
  have pos := hd.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < ∫ x, plat (ψ s a) (ψ s b) η (ψ s x) * (1 * ρ x + -1 * κ x) by rw [now]; exact one_pos))
  filter_upwards [pos] with t ht
  rw [split] at ht
  by_contra no
  push_neg at no
  have h₁ : (fun x => plat (ψ s a) (ψ s b) η (ψ t x) * ρ x) = fun _ => 0 := funext fun x => by
    by_cases h : x ≤ a ∨ b ≤ x
    · rw [ρo x h, mul_zero]
    · push_neg at h
      by_cases h' : ψ s a - η ≤ ψ t x
      · rw [plat_right hη (no x h.1.le h.2.le h').le, zero_mul]
      · rw [plat_left hη (not_le.mp h').le, zero_mul]
  rw [h₁, integral_zero, zero_sub] at ht
  have : 0 ≤ ∫ x, plat (ψ s a) (ψ s b) η (ψ t x) * κ x := integral_nonneg fun x => mul_nonneg plat_nonneg (κ0 x)
  linarith

/-- No point jumps. -/
theorem near (x : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ t in 𝓝 s, ψ s x - η < ψ t x ∧ ψ t x < ψ s x + η := by
  obtain ⟨a, ha⟩ := (ψ s).surjective (ψ s x - η / 2)
  obtain ⟨b, hb⟩ := (ψ s).surjective (ψ s x + η / 2)
  have la : a < x := (ψ s).lt_iff_lt.mp (by linarith)
  have lb : x < b := (ψ s).lt_iff_lt.mp (by linarith)
  filter_upwards [p.touch la (show 0 < η / 4 by linarith), p.touch lb (show 0 < η / 4 by linarith)] with t h k
  obtain ⟨y, _, y₂, y₃, _⟩ := h
  obtain ⟨z, z₁, _, _, z₄⟩ := k
  have := (ψ t).monotone y₂
  have := (ψ t).monotone z₁
  constructor <;> linarith

/-- The overlap of a moved wave with any weight changes at a rate. -/
theorem weigh {f χ : ℝ → ℝ} (hf : f ∈ Weight) (hχ : χ ∈ Weight) : DifferentiableAt ℝ (fun t => ∫ x, f (ψ t x) * χ x) s := by
  obtain ⟨L, L0, hL⟩ := out hf
  obtain ⟨c, hc⟩ := (ψ s).surjective (L + 1)
  obtain ⟨κ, hκ, κ0, κ1, κo⟩ := unit (show c < c + 1 by linarith)
  obtain ⟨k, hk, ek⟩ := primitive (plus 1 (-∫ x, χ x) hχ hκ) (by
    rw [integral_add ((integrable' hχ).const_mul _) ((integrable' hκ).const_mul _), integral_const_mul, integral_const_mul, κ1]; ring)
  obtain ⟨d, hd, _⟩ := p.rate _ hf k hk
  rw [ek] at hd
  refine (hd.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [p.near c one_pos] with t ht
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show f (ψ t x) * χ x = f (ψ t x) * (1 * χ x + (-∫ x, χ x) * κ x)
  by_cases h : x ≤ c
  · rw [κo x (Or.inl h)]; ring
  · push_neg at h
    have := (ψ t).monotone h.le
    rw [hL _ (le_abs'.mpr (Or.inr (by linarith [ht.1]))), zero_mul, zero_mul]

/-- The same for any smooth function of the points. -/
theorem weigh' {g χ : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hχ : χ ∈ Weight) : DifferentiableAt ℝ (fun t => ∫ x, g (ψ t x) * χ x) s := by
  obtain ⟨L, L0, hL⟩ := out hχ
  -- The plateau reaches further than the points can get in a short time.
  have hf : (fun x => g x * plat (ψ s (-L) - 1) (ψ s L + 1) 1 x) ∈ Weight := mul hg (plat_mem one_pos)
  refine (p.weigh hf hχ).congr_of_eventuallyEq ?_
  filter_upwards [p.near (-L) one_pos, p.near L one_pos] with t h k
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show g (ψ t x) * χ x = g (ψ t x) * plat (ψ s (-L) - 1) (ψ s L + 1) 1 (ψ t x) * χ x
  by_cases hx : L ≤ |x|
  · rw [hL x hx, mul_zero, mul_zero]
  · push_neg at hx
    have h₁ := (ψ t).monotone (abs_lt.mp hx).1.le
    have h₂ := (ψ t).monotone (abs_lt.mp hx).2.le
    rw [plat_one one_pos (by linarith [h.1]) (by linarith [k.2]), mul_one]

/-- In a short time the square of the change is small against the time. -/
theorem small {χ : ℝ → ℝ} (hχ : χ ∈ Weight) (pos : ∀ x, 0 ≤ χ x) : HasDerivAt (fun t => ∫ x, (ψ t x - ψ s x) ^ 2 * χ x) 0 s := by
  have h₀ : (fun x => ψ s x * χ x) ∈ Weight := mul p.smooth hχ
  have split : (fun t => ∫ x, (ψ t x - ψ s x) ^ 2 * χ x) = fun t => (∫ x, (ψ t x) ^ 2 * χ x) - 2 * (∫ x, ψ t x * (ψ s x * χ x)) + ∫ x, (ψ s x) ^ 2 * χ x := funext fun t => by
    have i₁ := integrable ((cont (ψ := ψ) t).pow 2) hχ
    have i₂ := integrable (cont (ψ := ψ) t) h₀
    have i₃ := integrable ((cont (ψ := ψ) s).pow 2) hχ
    have i₁₂ : Integrable fun x => (ψ t x) ^ 2 * χ x - 2 * (ψ t x * (ψ s x * χ x)) := i₁.sub (i₂.const_mul 2)
    rw [← integral_const_mul, ← integral_sub i₁ (i₂.const_mul 2), ← integral_add i₁₂ i₃]
    exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ - _ + _; ring)
  have d : DifferentiableAt ℝ (fun t => ∫ x, (ψ t x - ψ s x) ^ 2 * χ x) s := by
    rw [split]
    exact ((p.weigh' (g := fun y => y ^ 2) (contDiff_id.pow 2) hχ).sub ((p.weigh' (g := fun y => y) contDiff_id h₀).const_mul 2)).add_const _
  have low : IsLocalMin (fun t => ∫ x, (ψ t x - ψ s x) ^ 2 * χ x) s := Eventually.of_forall fun t => by
    show ∫ x, (ψ s x - ψ s x) ^ 2 * χ x ≤ ∫ x, (ψ t x - ψ s x) ^ 2 * χ x
    have : (fun x => (ψ s x - ψ s x) ^ 2 * χ x) = fun _ => 0 := funext fun x => by rw [sub_self]; ring
    rw [this, integral_zero]
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (pos x)
  have := d.hasDerivAt
  rwa [low.hasDerivAt_eq_zero this] at this

end Passes

/-- A smooth wave differs from its tangent by the square of the step. -/
theorem taylor {f : ℝ → ℝ} (hf : f ∈ Weight) : ∃ C, 0 ≤ C ∧ ∀ a b, |f b - f a - deriv f a * (b - a)| ≤ C * (b - a) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := bound (slope (slope hf))
  have lip : ∀ a b, |deriv f b - deriv f a| ≤ C * |b - a| := fun a b => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv f) (C := C) (s := univ) (x := a) (y := b) (fun x _ => ((slope hf).1.differentiable (by simp)) x) (fun x _ => hC x) convex_univ trivial trivial
    exact this
  refine ⟨C, C0, fun a b => ?_⟩
  have d : ∀ x, HasDerivAt (fun y => f y - deriv f a * y) (deriv f x - deriv f a) x := fun x => by
    have := ((hf.1.differentiable (by simp)) x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv f a))
    rwa [mul_one] at this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun y => f y - deriv f a * y) (C := C * |b - a|) (s := uIcc a b) (x := a) (y := b) (fun x _ => (d x).hasDerivWithinAt) (fun x hx => (lip a x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) C0)) (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg (b - a))] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  ring

namespace Passes
variable (p : Passes ψ s)
include p

/-- The rate for any wave `f` comes from the rate for the points. -/
theorem chain {f χ : ℝ → ℝ} (hf : f ∈ Weight) (hχ : χ ∈ Weight) : deriv (fun t => ∫ x, f (ψ t x) * χ x) s = deriv (fun t => ∫ x, ψ t x * (deriv f (ψ s x) * χ x)) s := by
  obtain ⟨C, C0, hC⟩ := taylor hf
  obtain ⟨L, L0, hL⟩ := out hχ
  obtain ⟨B, B0, hB⟩ := bound hχ
  have hb : (fun x => C * B * plat (-L) L 1 x) ∈ Weight := mul contDiff_const (plat_mem one_pos)
  have hw : (fun x => deriv f (ψ s x) * χ x) ∈ Weight := mul ((slope hf).1.comp p.smooth) hχ
  have d₁ := (p.weigh hf hχ).hasDerivAt
  have d₂ := (p.weigh' (g := fun y => y) contDiff_id hw).hasDerivAt
  have d := d₁.sub d₂
  let c : ℝ := (∫ x, f (ψ s x) * χ x) - ∫ x, ψ s x * (deriv f (ψ s x) * χ x)
  have rest : ∀ t, |(∫ x, f (ψ t x) * χ x) - (∫ x, ψ t x * (deriv f (ψ s x) * χ x)) - c| ≤ ∫ x, (ψ t x - ψ s x) ^ 2 * (C * B * plat (-L) L 1 x) := fun t => by
    have i : ∀ r, Integrable fun x => f (ψ r x) * χ x - ψ r x * (deriv f (ψ s x) * χ x) := fun r => (integrable (hf.1.continuous.comp (cont r)) hχ).sub (integrable (cont r) hw)
    have j : ∀ r, (∫ x, f (ψ r x) * χ x) - (∫ x, ψ r x * (deriv f (ψ s x) * χ x)) = ∫ x, (f (ψ r x) * χ x - ψ r x * (deriv f (ψ s x) * χ x)) := fun r => (integral_sub (f := fun x => f (ψ r x) * χ x) (integrable (hf.1.continuous.comp (cont r)) hχ) (integrable (cont r) hw)).symm
    have e : (∫ x, f (ψ t x) * χ x) - (∫ x, ψ t x * (deriv f (ψ s x) * χ x)) - c = ∫ x, (f (ψ t x) - f (ψ s x) - deriv f (ψ s x) * (ψ t x - ψ s x)) * χ x := by
      show _ - _ - (_ - _) = _
      rw [j, j, ← integral_sub (i t) (i s)]
      exact integral_congr_ae (Eventually.of_forall fun x => by show _ - _ - (_ - _) = _; ring)
    rw [e]
    refine norm_integral_le_of_norm_le (f := fun x => (f (ψ t x) - f (ψ s x) - deriv f (ψ s x) * (ψ t x - ψ s x)) * χ x) (integrable (((cont (ψ := ψ) t).sub (cont (ψ := ψ) s)).pow 2) hb) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : L ≤ |x|
    · rw [hL x hx, abs_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg C0 B0) plat_nonneg)
    · push_neg at hx
      rw [plat_one one_pos (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le]
      calc _ ≤ C * (ψ t x - ψ s x) ^ 2 * B := mul_le_mul (hC _ _) (hB x) (abs_nonneg _) (mul_nonneg C0 (sq_nonneg _))
        _ = _ := by ring
  have zero : HasDerivAt (fun t => (∫ x, f (ψ t x) * χ x) - (∫ x, ψ t x * (deriv f (ψ s x) * χ x))) 0 s := by
    have sm := p.small hb fun x => mul_nonneg (mul_nonneg C0 B0) plat_nonneg
    rw [hasDerivAt_iff_isLittleO] at sm ⊢
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)) sm
    have : ∫ x, (ψ s x - ψ s x) ^ 2 * (C * B * plat (-L) L 1 x) = 0 := by
      have : (fun x => (ψ s x - ψ s x) ^ 2 * (C * B * plat (-L) L 1 x)) = fun _ => 0 := funext fun x => by rw [sub_self]; ring
      rw [this, integral_zero]
    rw [this, sub_zero, smul_zero, sub_zero, sub_zero, one_mul]
    exact (rest t).trans (le_abs_self _)
  exact sub_eq_zero.mp (d.unique zero)

/-- **The parts of the wave do not go up**, on average with any weight. -/
theorem fall {χ : ℝ → ℝ} (hχ : χ ∈ Weight) (pos : ∀ x, 0 ≤ χ x) : deriv (fun t => ∫ x, ψ t x * χ x) s ≤ 0 := by
  have sd : ContDiff ℝ ∞ (deriv (ψ s)) := (contDiff_infty_iff_deriv.mp p.smooth).2
  have si : ContDiff ℝ ∞ fun x => (deriv (ψ s) x)⁻¹ := sd.inv fun x => (p.up x).ne'
  have m : ∀ {g : ℝ → ℝ}, g ∈ Weight → (fun x => (deriv (ψ s) x)⁻¹ * g x) ∈ Weight := fun hg => mul si hg
  have en : Energy fun g => -deriv (fun t => ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * g x)) s := by
    refine ⟨fun a b f hf g hg => ?_, fun g hg z => ?_⟩
    · have d := ((p.weigh' (g := fun y => y) contDiff_id (m hf)).hasDerivAt.const_mul a).add ((p.weigh' (g := fun y => y) contDiff_id (m hg)).hasDerivAt.const_mul b)
      have e : (fun t => ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * (a * f x + b * g x))) = fun t => a * (∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * f x)) + b * ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * g x) := funext fun t => by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable (cont (ψ := ψ) t) (m hf)).const_mul a) ((integrable (cont (ψ := ψ) t) (m hg)).const_mul b)]
        exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ + _; ring)
      show -deriv (fun t => ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * (a * f x + b * g x))) s = _
      rw [e]
      exact (congrArg Neg.neg d.deriv).trans (by ring)
    · obtain ⟨h, hh, eh⟩ := primitive hg z
      have hf : (fun y => h ((ψ s).symm y)) ∈ Weight := carried hh p.back
      obtain ⟨d, hd, sign⟩ := p.rate _ hf h hh
      have d0 := sign fun x => by show h x = h ((ψ s).symm (ψ s x)); rw [(ψ s).symm_apply_apply]
      have c := p.chain hf (slope hh)
      rw [hd.deriv] at c
      have e : ∀ x, deriv (fun y => h ((ψ s).symm y)) (ψ s x) = (deriv (ψ s) x)⁻¹ * g x := fun x => by
        have d₁ : HasDerivAt (ψ s) (deriv (ψ s) x) x := ((p.smooth.differentiable (by simp)) x).hasDerivAt
        have d₂ := ((hf.1.differentiable (by simp)) (ψ s x)).hasDerivAt.comp x d₁
        have same : ((fun y => h ((ψ s).symm y)) ∘ ψ s) = h := funext fun x => by show h ((ψ s).symm (ψ s x)) = h x; rw [(ψ s).symm_apply_apply]
        rw [same] at d₂
        have := d₂.deriv
        rw [eh] at this
        rw [this, mul_comm, mul_assoc, mul_inv_cancel₀ (p.up x).ne', mul_one]
      have same : (fun t => ∫ x, ψ t x * (deriv (fun y => h ((ψ s).symm y)) (ψ s x) * deriv h x)) = fun t => ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * (g x * g x)) := funext fun t =>
        integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [e, eh]; ring)
      rw [same] at c
      show 0 ≤ -deriv (fun t => ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * (g x * g x))) s
      rw [← c]; linarith
  have := en.whole (χ := fun x => deriv (ψ s) x * χ x) (mul sd hχ) fun x => mul_nonneg (p.up x).le (pos x)
  have same : (fun t => ∫ x, ψ t x * ((deriv (ψ s) x)⁻¹ * (deriv (ψ s) x * χ x))) = fun t => ∫ x, ψ t x * χ x := funext fun t =>
    integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; rw [inv_mul_cancel_left₀ (p.up x).ne'])
  rw [same] at this
  linarith

end Passes

/-- **Every part of the wave goes the same way, at every point and at every time.** -/
theorem forward (p : ∀ s, Passes ψ s) {a b : ℝ} (l : a ≤ b) (x : ℝ) : ψ b x ≤ ψ a x := by
  by_contra no
  push_neg at no
  have near : ∀ᶠ y in 𝓝 x, ψ a y < ψ b y := (isOpen_lt (cont a) (cont b)).mem_nhds no
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp near
  have hχ := plat_mem (a := x) (b := x) (show 0 < r / 2 by linarith)
  have anti : Antitone fun t => ∫ y, ψ t y * plat x x (r / 2) y := antitone_of_deriv_nonpos (fun s => (p s).weigh' (g := fun y => y) contDiff_id hχ) fun s => (p s).fall hχ fun _ => plat_nonneg
  have h : ∫ y, ψ b y * plat x x (r / 2) y ≤ ∫ y, ψ a y * plat x x (r / 2) y := anti l
  have pos : 0 < ∫ y, (ψ b y - ψ a y) * plat x x (r / 2) y := by
    refine ((((cont b).sub (cont a)).mul hχ.1.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hχ.2.mul_left (fun y => ?_) ?_)
    · show 0 ≤ (ψ b y - ψ a y) * plat x x (r / 2) y
      by_cases hy : |y - x| < r
      · exact mul_nonneg (sub_nonneg.mpr (hr (by rwa [Real.dist_eq])).le) plat_nonneg
      · have : plat x x (r / 2) y = 0 := by
          rcases le_abs'.mp (not_lt.mp hy) with h | h
          · exact plat_left (by linarith) (by linarith)
          · exact plat_right (by linarith) (by linarith)
        rw [this, mul_zero]
    · show (ψ b x - ψ a x) * plat x x (r / 2) x ≠ 0
      rw [plat_one (by linarith) le_rfl le_rfl, mul_one]
      exact (sub_pos.mpr no).ne'
  have e : ∫ y, (ψ b y - ψ a y) * plat x x (r / 2) y = (∫ y, ψ b y * plat x x (r / 2) y) - ∫ y, ψ a y * plat x x (r / 2) y := by
    rw [← integral_sub (integrable (cont b) hχ) (integrable (cont a) hχ)]
    exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ - _; ring)
  linarith

#print axioms Passes.near
#print axioms Passes.chain
#print axioms Passes.fall
#print axioms forward
end Passing
