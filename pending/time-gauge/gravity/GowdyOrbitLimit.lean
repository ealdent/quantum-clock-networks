import GowdyOrbitLimitWeight

/-! # The strong limit is independent of the order of exhausting finite supports -/
noncomputable section
namespace ADM.Gowdy.OrbitLimit
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (exp)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

variable {X Y : ℕ → ℝ}

theorem nested_inner {S T : Finset ℕ} (hst : S ⊆ T) (X Y : ℕ → ℝ) (r : ℝ) :
    ⟪OrbitPack.input S X Y r, OrbitPack.input T X Y r⟫_ℂ =
      (exp (-r^2/4 * ((∑ i ∈ T, (X i ^ 2 + Y i ^ 2)) -
        ∑ i ∈ S, (X i ^ 2 + Y i ^ 2))) : ℂ) := by
  let U := fun i => if i ∈ S then X i else 0
  let V := fun i => if i ∈ S then Y i else 0
  have he : OrbitPack.input T U V r = OrbitPack.input S X Y r := by
    unfold OrbitPack.input
    apply congrArg gen
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp only [OrbitPack.data, if_pos (hst hi), U, V, if_pos hi]
    by_cases ht : i ∈ T <;> simp [OrbitPack.data, ht, hi, U, V, OrbitPack.label, origin]
  have hd : OrbitPack.distanceSq T U V X Y 0 =
      (∑ i ∈ T, (X i ^ 2 + Y i ^ 2)) - ∑ i ∈ S, (X i ^ 2 + Y i ^ 2) := by
    change (∑ i ∈ T, term U V X Y 0 i) = _
    rw [← Finset.sum_sdiff_eq_sub hst]
    have h : (∑ i ∈ T \ S, term U V X Y 0 i) = ∑ i ∈ T, term U V X Y 0 i := by
      refine Finset.sum_subset Finset.sdiff_subset fun i hit hi => ?_
      have his : i ∈ S := by
        by_contra hn
        exact hi (Finset.mem_sdiff.mpr ⟨hit,hn⟩)
      simp [term, U, V, his]
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [term, U, V, (Finset.mem_sdiff.mp hi).2]
  have hg := OrbitPack.gram T U V X Y r 0
  rw [he, shift_zero, hd] at hg
  exact hg

def tail (S : Finset ℕ) (X Y : ℕ → ℝ) : ℝ :=
  (∑' i, (X i ^ 2 + Y i ^ 2)) - ∑ i ∈ S, (X i ^ 2 + Y i ^ 2)

theorem tail_inner (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) (S : Finset ℕ) :
    ⟪OrbitPack.input S X Y r, input X Y r⟫_ℂ = (exp (-r^2/4 * tail S X Y) : ℂ) := by
  have h₁ := (tendsto_const_nhds (x := OrbitPack.input S X Y r)).inner (𝕜 := ℂ)
    (input_tendsto hs r)
  have h₂ := (hs.hasSum.tendsto_sum_nat.sub_const (∑ i ∈ S, (X i ^ 2 + Y i ^ 2))).const_mul
    (-r^2/4)
  apply tendsto_nhds_unique h₁
  refine (((Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
    h₂))).congr' ?_
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop S)] with n hn
  exact (nested_inner hn X Y r).symm

theorem error_sq (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) (S : Finset ℕ) :
    ‖OrbitPack.input S X Y r - input X Y r‖ ^ 2 =
      2 * (1 - exp (-r^2/4 * tail S X Y)) := by
  rw [norm_sub_sq (𝕜 := ℂ), OrbitPack.input_unit, input_unit, tail_inner hs]
  change 1 ^ 2 - 2 * Complex.re _ + 1 ^ 2 = _
  rw [Complex.ofReal_re]
  ring

theorem error_le (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) (S : Finset ℕ) :
    ‖OrbitPack.input S X Y r - input X Y r‖ ^ 2 ≤ r^2 / 2 * tail S X Y := by
  rw [error_sq hs]
  linarith only [Real.add_one_le_exp (-r^2/4 * tail S X Y)]

theorem input_net (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun S => OrbitPack.input S X Y r) atTop (𝓝 (input X Y r)) := by
  have h₀ : Tendsto (fun S => r^2 / 2 * tail S X Y) atTop (𝓝 0) := by
    have ht : Tendsto (fun S : Finset ℕ => ∑ i ∈ S, (X i ^ 2 + Y i ^ 2)) atTop
        (𝓝 (∑' i, (X i ^ 2 + Y i ^ 2))) := hs.hasSum
    have hm := ((tendsto_const_nhds (x := ∑' i, (X i ^ 2 + Y i ^ 2))).sub ht).const_mul (r^2/2)
    rw [sub_self, mul_zero] at hm
    exact hm
  have h : Tendsto (fun S => ‖OrbitPack.input S X Y r - input X Y r‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (error_le hs r) h₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

theorem projection_net (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun S => OrbitPack.projection S X Y r) atTop (𝓝 (projection X Y r)) := by
  simp only [OrbitPack.projection_eq]
  exact (fixed.orthogonalProjection.continuous.tendsto _).comp (input_net hs r)

theorem prepared_net (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun S => OrbitPack.prepared S X Y r) atTop (𝓝 (prepared X Y r)) :=
  normalize_tendsto hs r (projection_net hs r)

private theorem renormalize_error {a b : ℝ} {x y : fixed} (ha : 0 < a) (hb : 0 < b)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (a*b) * ‖x-y‖^2 ≤ ‖(a:ℂ) • x - (b:ℂ) • y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, hx, hy]
  change a*b * (1^2 - 2 * (⟪x,y⟫_ℂ).re + 1^2) ≤
    (a * 1)^2 - 2 * ((a:ℂ) * ((b:ℂ) * ⟪x,y⟫_ℂ)).re + (b * 1)^2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith only [sq_nonneg (a-b)]

/-- Explicit squared error after the orthogonal projection and normalization. -/
theorem prepared_error {r C : ℝ} (hr : 1 ≤ r) (hc : ∀ S, OrbitPack.budget S X Y ≤ C)
    (S : Finset ℕ) :
    ‖OrbitPack.prepared S X Y r - prepared X Y r‖ ^ 2 ≤
      r^3 * tail S X Y / (2 * OrbitPack.reserve C) := by
  have hs := summable_of_budget hc
  have ha := OrbitPack.weight_pos S X Y r
  have hb := weight_pos hs r
  have hw : OrbitPack.reserve C / r ≤ OrbitPack.weight S X Y r * weight X Y r := by
    rcases le_total (OrbitPack.weight S X Y r) (weight X Y r) with h|h
    · refine (OrbitPack.weight_lower hr (hc S)).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left h ha.le
    refine (weight_lower hr hc).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right h hb.le
  have hp : (weight X Y r:ℂ) • prepared X Y r = projection X Y r := by
    rw [prepared, if_neg hb.ne', smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),
      one_smul]
  have hl := renormalize_error ha hb (OrbitPack.prepared_unit S X Y r) (prepared_unit X Y r)
  rw [OrbitPack.prepared_eq, hp, OrbitPack.projection_eq, projection, ← map_sub] at hl
  have hm := (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans hl
  have hu := hm.trans (pow_le_pow_left₀ (norm_nonneg _)
    (fixed.norm_orthogonalProjection_apply_le _) 2)
  have h₀ := div_pos (OrbitPack.reserve_pos C) (zero_lt_one.trans_le hr)
  refine le_trans ((le_div_iff₀' h₀).mpr (hu.trans (error_le hs r S))) ?_
  exact le_of_eq (by rw [div_div_eq_mul_div]; ring)

/-- A sufficient tail condition when the cutoff and coherent scale vary together. -/
theorem moving_scale {ι : Type*} {l : Filter ι} {S : ι → Finset ℕ} {r : ι → ℝ} {C : ℝ}
    (hc : ∀ T, OrbitPack.budget T X Y ≤ C) (hr : ∀ᶠ i in l, 1 ≤ r i)
    (he : Tendsto (fun i => r i ^ 3 * tail (S i) X Y) l (𝓝 0)) :
    Tendsto (fun i => ‖OrbitPack.prepared (S i) X Y (r i) - prepared X Y (r i)‖) l (𝓝 0) := by
  have hu := he.div_const (2 * OrbitPack.reserve C)
  rw [zero_div] at hu
  have h : Tendsto (fun i => ‖OrbitPack.prepared (S i) X Y (r i) - prepared X Y (r i)‖^2)
      l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (hr.mono fun i hi => prepared_error hi hc (S i)) hu
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

#print axioms prepared_error
#print axioms moving_scale
#print axioms nested_inner
#print axioms tail
#print axioms tail_inner
#print axioms error_sq
#print axioms error_le
#print axioms input_net
#print axioms projection_net
#print axioms prepared_net
end ADM.Gowdy.OrbitLimit
