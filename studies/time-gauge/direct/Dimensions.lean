import Threshold
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- Space with any number of dimensions. The energy of the waves falls at least like the power `-2/d` of the volume, and one half is the power that is needed. -/
namespace Dimensions
open Complex MeasureTheory Set Filter Topology Sinks Beside Upheld Paired Threshold
open scoped InnerProductSpace

variable {M : Type*} [MeasurableSpace M]

/-- One universe with `d` dimensions of space, seen in its own metric. `ω` is the rate at which lengths grow at each place when the volume grows and the waves and the matter are held fixed.
    The constraint says that the curvature is `G - t`, with the energy `G` of waves and matter and the square `t` of the expansion rate without the part of empty space. -/
structure Stretch (μ : Measure M) (d : ℝ) (Δω ω G G' : M → ℝ) (t r V : ℝ) : Prop where
  V0 : 0 < V
  d0 : 1 ≤ d
  vol : ∫ _, (1 : ℝ) ∂μ = V
  one : ∫ x, d * ω x ∂μ = 1
  /-- The change of the curvature `G - t` when lengths are stretched by `1 + ω`. -/
  rate : ∀ x, -2 * (d - 1) * Δω x - 2 * (G x - t) * ω x = G' x - r
  /-- The energy density of waves and matter falls at least like the inverse square of the length scale. -/
  thin : ∀ x, G' x * ω x ≤ -2 * G x * ω x ^ 2
  /-- The integral of `ω Δω` is that of `-|∇ω|²`. -/
  green : ∫ x, ω x * Δω x ∂μ ≤ 0
  i₁ : Integrable ω μ
  i₂ : Integrable (fun x => ω x ^ 2) μ
  i₃ : Integrable (fun x => ω x * Δω x) μ
  i₄ : Integrable (fun _ => (1 : ℝ)) μ

/-- **In `d` dimensions the energy falls at least like the power `-2/d` of the volume.** -/
theorem thins {μ : Measure M} {d : ℝ} {Δω ω G G' : M → ℝ} {t r V : ℝ} (h : Stretch μ d Δω ω G G' t r V) (t0 : 0 ≤ t) : r ≤ -(2 / d / V) * t := by
  have V0 := h.V0
  have d1 := h.d0
  have d0 : 0 < d := by linarith
  have a1 : ∫ x, ω x ∂μ = 1 / d := by
    have := h.one
    rw [integral_const_mul] at this
    rw [eq_div_iff d0.ne']; linarith
  have point : ∀ x, 2 * t * ω x ^ 2 ≤ 2 * (d - 1) * (ω x * Δω x) + -r * ω x := fun x => by
    have := h.rate x
    have k := h.thin x
    have e : G' x * ω x = (-2 * (d - 1) * Δω x - 2 * (G x - t) * ω x + r) * ω x := by rw [this]; ring
    rw [e] at k
    nlinarith
  have total := integral_mono (h.i₂.const_mul (2 * t)) ((h.i₃.const_mul (2 * (d - 1))).add (h.i₁.const_mul (-r))) point
  have s := integral_add (h.i₃.const_mul (2 * (d - 1))) (h.i₁.const_mul (-r))
  simp only [Pi.add_apply] at s total
  rw [s, integral_const_mul, integral_const_mul, integral_const_mul, a1] at total
  have big : 1 / d ^ 2 / V ≤ ∫ x, ω x ^ 2 ∂μ := by
    set c := 1 / d / V with hc
    have nn : 0 ≤ ∫ x, (ω x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (ω x - c) ^ 2) = fun x => ω x ^ 2 - (2 * c * ω x - c ^ 2 * 1) := by funext x; ring
    have j₂ : Integrable (fun x => 2 * c * ω x) μ := h.i₁.const_mul _
    have j₁ : Integrable (fun _ : M => c ^ 2 * (1 : ℝ)) μ := h.i₄.const_mul _
    have j : Integrable (fun x => 2 * c * ω x - c ^ 2 * 1) μ := j₂.sub j₁
    rw [e, integral_sub h.i₂ j, integral_sub j₂ j₁, integral_const_mul, integral_const_mul, a1, h.vol] at nn
    have : 2 * c * (1 / d) - c ^ 2 * V = 1 / d ^ 2 / V := by rw [hc]; field_simp; ring
    linarith
  have k1 := mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ 2 * t)
  have k2 : 2 * (d - 1) * ∫ x, ω x * Δω x ∂μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h.green
  have k3 : 2 * t * (1 / d ^ 2 / V) ≤ -r * (1 / d) := by linarith
  have e : -(2 / d / V) * t = -d * (2 * t * (1 / d ^ 2 / V)) := by field_simp
  have e2 : r = -d * (-r * (1 / d)) := by field_simp
  rw [e, e2]
  nlinarith

/-- **Three dimensions are the most.** The power `2/d` is above one half exactly if there are fewer than four dimensions. -/
theorem fewer_than_four {d : ℝ} (d0 : 0 < d) : 1 / 2 < 2 / d ↔ d < 4 := by
  rw [div_lt_div_iff₀ two_pos d0]; constructor <;> intro <;> linarith

/-- With four or more dimensions, waves that are longer than the horizon already break Schrödinger's equation with the sum of all energies: no history that obeys it, except zero, stays close to a solution of the equation without time. -/
theorem four_or_more {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d c κ a : ℝ} {g f ψ : ℝ → E} (d4 : 4 ≤ d) (c0 : 0 < c) (κ0 : 0 < κ) (a0 : 0 < a)
    (t : Timeless (even c (2 / d)) κ a g f) (l : Lives (even c (2 / d)) κ a ψ) (close : Tendsto (fun v => g v - ψ v) atTop (𝓝 0)) : ∀ v, a ≤ v → ψ v = 0 :=
  never c0 (by positivity) (by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith) κ0 a0 t l close

/-- Such an energy fits the main theorem if the power is above one half. -/
theorem even_holds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c q a : ℝ} (c0 : 0 < c) (q0 : 1 / 2 < q) (a0 : 0 < a) :
    Holds (E := E) (even c q) (fun v => ((c * (-q / v * v ^ (-q)) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E) q (c * a ^ (-q)) 0 a where
  a0 := a0
  q0 := q0
  M0 := by positivity
  m0 := le_rfl
  half := by norm_num
  less := by positivity
  sym := fun v _ x y => by simp only [even, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, conj_ofReal]
  low := fun v hv x => by
    have p := Real.rpow_pos_of_pos (a0.trans_le hv) (-q)
    have s : 0 ≤ (⟪x, x⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ)
    simp only [even, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, re_ofReal_mul]
    rw [zero_mul, neg_zero, zero_mul]
    exact mul_nonneg (by positivity) s
  der := fun v hv => ((((power (p := -q) (a0.trans_le hv)).const_mul c).ofReal_comp).smul_const (ContinuousLinearMap.id ℂ E))
  falls := fun v hv x => by
    simp only [even, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, re_ofReal_mul]
    apply le_of_eq; ring
  start := by
    rw [even, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

/-- With three dimensions the same waves do no harm. -/
theorem three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {c κ a : ℝ} {g f : ℝ → E} (c0 : 0 < c) (a0 : 0 < a) (t : Timeless (even c (2 / 3)) κ a g f) :
    ∃ ψ, Lives (even c (2 / 3)) κ a ψ ∧ Tendsto (fun v => g v - ψ v) atTop (𝓝 0) := by
  have h := even_holds (E := E) (q := 2 / 3) c0 (by norm_num) a0
  obtain ⟨ψ, χ, l, near, -⟩ := to_one_time h t
  have k := (far_fades (κ := κ) h).mul_const (max ‖g a‖ ‖f a‖)
  rw [zero_mul] at k
  exact ⟨ψ, l.1, squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop a] with v hv using (near v hv).1) k⟩

end Dimensions

#print axioms Dimensions.thins
#print axioms Dimensions.fewer_than_four
#print axioms Dimensions.four_or_more
#print axioms Dimensions.even_holds
#print axioms Dimensions.three
