import Finely

/- **Without a record the sum of black holes shows, for every size of the large number `κ`.**

The state without time is a sum of two quick waves, so of two black holes, with the contents `φ 0` and `φ 1`.

**What is proved** (`sum_shows`). Take the difference between the answers of the state and of the mixture at each size of space, without its sign, and add it up over the sizes. It is at least the average of `‖⟪φ 0, φ 1⟫‖ ^ 2 / G`, up to `C / κ`, where `G` bounds `‖⟪φ 0, φ 1⟫‖`. So it does not go to zero for large `κ`, unless the contents of the two black holes are at right angles. For example, an empty content has nothing that tells the two black holes apart, and then there are questions about the sizes of space that show the sum.

Together with `Finely` this says: a state without time is a mixture of black holes, for every question about the sizes of space, just as far as its content tells the black holes apart.

What this does not show. Only two waves are treated. The bound from below and the one in `Finely` are not equal: one has the square of what the contents have in common, and the other one has it without the square. -/
namespace Sumshows
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Heavyroad Mixedholes Mixedanswers Mixedinside Finely Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A number and its mirror image: how large twice the real part is, on the average over its phase. -/
theorem twice (z : ℂ) {G : ℝ} (G0 : 0 < G) (hG : ‖z‖ ≤ G) : (‖z‖ ^ 2 + (z ^ 2).re) / G ≤ |2 * z.re| := by
  have a : ‖z‖ ^ 2 + (z ^ 2).re = 2 * |z.re| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, pow_two z, Complex.mul_re]
    ring
  have b : |z.re| ≤ G := (Complex.abs_re_le_norm z).trans hG
  rw [a, div_le_iff₀ G0, abs_mul, abs_two]
  nlinarith [abs_nonneg z.re]

/-- **What two waves show at one place.** -/
theorem fringe (κ x y : ℝ) (u v : W) {G : ℝ} (G0 : 0 < G) (hG : ‖⟪u, v⟫_ℂ‖ ≤ G) :
    (‖⟪u, v⟫_ℂ‖ ^ 2 + (turn (κ * (2 * (y - x))) * ⟪u, v⟫_ℂ ^ 2).re) / G ≤ ‖⟪turn (κ * x) • u + turn (κ * y) • v, turn (κ * x) • u + turn (κ * y) • v⟫_ℂ - (⟪u, u⟫_ℂ + ⟪v, v⟫_ℂ)‖ := by
  obtain ⟨z, hz⟩ : ∃ z, z = turn (κ * (y - x)) * ⟪u, v⟫_ℂ := ⟨_, rfl⟩
  have c := fun a b (p r : W) => cross κ a b (ContinuousLinearMap.id ℂ W) p r
  simp only [ContinuousLinearMap.id_apply] at c
  have z0 : turn 0 = 1 := by simp [turn]
  have e : ⟪turn (κ * x) • u + turn (κ * y) • v, turn (κ * x) • u + turn (κ * y) • v⟫_ℂ - (⟪u, u⟫_ℂ + ⟪v, v⟫_ℂ) = z + (starRingEnd ℂ) z := by
    have m : ⟪turn (κ * y) • v, turn (κ * x) • u⟫_ℂ = (starRingEnd ℂ) z := by rw [← inner_conj_symm, c, hz]
    rw [inner_add_left, inner_add_right, inner_add_right, m, c, c, c, ← hz, sub_self, sub_self, mul_zero, z0, one_mul, one_mul]
    ring
  have n : ‖z‖ = ‖⟪u, v⟫_ℂ‖ := by rw [hz, norm_mul, turn_norm, one_mul]
  have s : turn (κ * (2 * (y - x))) * ⟪u, v⟫_ℂ ^ 2 = z ^ 2 := by
    rw [hz, mul_pow, pow_two (turn _), ← turn_add]
    congr 2
    ring
  rw [e, s, ← n, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs]
  exact twice z G0 (n ▸ hG)

/-- The fast part of the pattern adds up to almost nothing. -/
theorem fast_part {T c₀ c₁ q p : ℝ} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (ne : q ≠ p) {g gc : ℝ → ℝ → ℂ} (gw : Continuous fun p : ℝ × ℝ => g p.1 p.2) (gcw : Continuous fun p : ℝ × ℝ => gc p.1 p.2) (d : ∀ s c, HasDerivAt (g s) (gc s c) c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ, 0 < κ → ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
      -(C / κ) ≤ ∫ s in s₀..s₁, ∫ c in u..v, (turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2).re := by
  have i : p⁻¹ ≠ q⁻¹ := fun h => ne (inv_injective h).symm
  obtain ⟨C, C0, h⟩ := apart (W := ℂ) (σ := fun _ _ => 0) (σc := fun _ _ => 0) (σcc := fun _ _ => 0) (τ := fun s c => 2 * ((c / p + p * s) - (c / q + q * s))) (τc := fun _ _ => 2 * (1 / p - 1 / q)) (τcc := fun _ _ => 0)
    (χ := fun _ _ => 1) (χc := fun _ _ => 0) (η := fun s c => g s c ^ 2) (ηc := fun s c => 2 * g s c * gc s c) T0 c01 continuous_const continuous_const continuous_const (by fun_prop) continuous_const continuous_const
    continuous_const continuous_const (gw.pow 2) ((continuous_const.mul gw).mul gcw) (fun _ _ c _ => hasDerivAt_const c _) (fun _ _ c _ => hasDerivAt_const c _)
    (fun s _ c _ => ((((hasDerivAt_id c).div_const p).add_const (p * s)).sub (((hasDerivAt_id c).div_const q).add_const (q * s))).const_mul 2) (fun _ _ c _ => hasDerivAt_const c _) (fun _ _ c _ => hasDerivAt_const c _)
    (fun s _ c _ => by simpa using (d s c).pow 2) (fun _ _ => by
      rw [one_div, one_div]
      exact (mul_ne_zero two_ne_zero (sub_ne_zero.mpr i)).symm)
  refine ⟨T * C, by positivity, fun κ κ0 s₀ s₁ u v h0 h1 h2 k0 k1 k2 => ?_⟩
  have tc : Continuous fun p' : ℝ × ℝ => turn (κ * (2 * ((p'.2 / p + p * p'.1) - (p'.2 / q + q * p'.1)))) * g p'.1 p'.2 ^ 2 := ((Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p' : ℝ × ℝ => 2 * ((p'.2 / p + p * p'.1) - (p'.2 / q + q * p'.1)))).mul (gw.pow 2)
  have rows : ∀ s ∈ Icc s₀ s₁, -(C / κ) ≤ ∫ c in u..v, (turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2).re := fun s hs => by
    have b := h κ κ0 (ContinuousLinearMap.id ℂ ℂ) s ⟨h0.trans hs.1, hs.2.trans h2⟩ u v k0 k1 k2
    have e : ∀ c, ⟪wave κ (fun _ _ => 0) (fun _ _ => (1 : ℂ)) s c, (ContinuousLinearMap.id ℂ ℂ) (wave κ (fun s c => 2 * ((c / p + p * s) - (c / q + q * s))) (fun s c => g s c ^ 2) s c)⟫_ℂ = turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2 := fun c => by
      rw [Heavyroad.wave, Heavyroad.wave, cross, ContinuousLinearMap.id_apply, sub_zero]
      simp
    simp only [e] at b
    have row : Continuous fun c => turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2 := by
      have := tc.comp (Continuous.prodMk_right s)
      exact this
    have r : ∫ c in u..v, (turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2).re = (∫ c in u..v, turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2).re :=
      Complex.reCLM.intervalIntegral_comp_comm (row.intervalIntegrable _ _)
    have o : ‖(ContinuousLinearMap.id ℂ ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have le : C * ‖(ContinuousLinearMap.id ℂ ℂ)‖ / κ ≤ C / κ := by
      rw [div_le_div_iff_of_pos_right κ0]
      exact mul_le_of_le_one_right C0 o
    rw [r]
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (b.trans le))
  have rc : Continuous fun p' : ℝ × ℝ => (turn (κ * (2 * ((p'.2 / p + p * p'.1) - (p'.2 / q + q * p'.1)))) * g p'.1 p'.2 ^ 2).re := Complex.continuous_re.comp tc
  have cc : IntervalIntegrable (fun _ : ℝ => -(C / κ)) volume s₀ s₁ := continuous_const.intervalIntegrable _ _
  have low := intervalIntegral.integral_mono_on h1 cc ((inn (f := fun s c => (turn (κ * (2 * ((c / p + p * s) - (c / q + q * s)))) * g s c ^ 2).re) rc u v).intervalIntegrable _ _) rows
  refine le_trans ?_ low
  have x : 0 ≤ C / κ := by positivity
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_neg, neg_le_neg_iff, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) x

variable [CompleteSpace W]

/-- **The sum shows as far as the contents of the two black holes have something in common.** The state is the sum of two stories with the units `q 0` and `q 1`. Its answers at the single sizes of space differ from the ones of the mixture. Added up over the sizes of space, the difference is at least the average of `‖⟪φ 0, φ 1⟫‖ ^ 2 / G`, up to `C / κ`. Here `G` is any bound of `‖⟪φ 0, φ 1⟫‖`. So for large `κ` no error hides the sum, if nothing in the content tells the two black holes apart. -/
theorem sum_shows {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Timeinside.Within h h₁ h₂) {T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) {q : Fin 2 → ℝ} (q0 : ∀ i, q i ≠ 0) (diff : Function.Injective q)
    {ξ ξ₁ ξ₂ : Fin 2 → ℝ → W} (ξc : ∀ i, Continuous (ξ₂ i)) (dξ : ∀ i c, HasDerivAt (ξ i) (ξ₁ i c) c) (dξ₁ : ∀ i c, HasDerivAt (ξ₁ i) (ξ₂ i c) c) :
    ∃ φ : Fin 2 → ℝ → ℝ → W, (∀ i, Continuous fun p : ℝ × ℝ => φ i p.1 p.2) ∧ (∀ i c, φ i 0 c = ξ i c) ∧
      (∀ i n s, c₀ ≤ n + q i ^ 2 * s → HasDerivAt (fun s => φ i s (n + q i ^ 2 * s)) (-(Complex.I • q i • h s (n + q i ^ 2 * s) (φ i s (n + q i ^ 2 * s)))) s) ∧
      (∀ κ : ℝ, ∃ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) ∧
      ∀ G : ℝ, 0 < G → (∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖⟪φ 0 s c, φ 1 s c⟫_ℂ‖ ≤ G) → ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G' : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G' →
        (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) →
        ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
          1 / G * (∫ s in s₀..s₁, ∫ c in u..v, ‖⟪φ 0 s c, φ 1 s c⟫_ℂ‖ ^ 2) - C / κ ≤ ∫ s in s₀..s₁, ∫ c in u..v, ‖⟪Ψ s c, Ψ s c⟫_ℂ - (⟪φ 0 s c, φ 0 s c⟫_ℂ + ⟪φ 1 s c, φ 1 s c⟫_ℂ)‖ := by
  obtain ⟨φ, φc, φw, φcw, dφ, start, law, ex, C, κ₀, C0, k1, all⟩ := stories w T0 c0 c01 q0 diff ξc dξ dξ₁
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  choose B hB using fun i => k.exists_bound_of_continuousOn (φw i).continuousOn
  have bound : ∀ κ, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖∑ i, tale κ (q i) (φ i) s c‖ ≤ ∑ i, B i := fun κ s hs c hc => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [tale, norm_smul, beat_norm, one_mul]
    exact hB i (s, c) ⟨hs, hc⟩)
  have d0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  have gw : Continuous fun p : ℝ × ℝ => ⟪φ 0 p.1 p.2, φ 1 p.1 p.2⟫_ℂ := (φw 0).inner (𝕜 := ℂ) (φw 1)
  have gcw : Continuous fun p : ℝ × ℝ => ⟪φ 0 p.1 p.2, φc 1 p.1 p.2⟫_ℂ + ⟪φc 0 p.1 p.2, φ 1 p.1 p.2⟫_ℂ := ((φw 0).inner (𝕜 := ℂ) (φcw 1)).add ((φcw 0).inner (𝕜 := ℂ) (φw 1))
  obtain ⟨D, D0, fast⟩ := fast_part T0.le c01 (diff.ne (by decide : (0 : Fin 2) ≠ 1)) (g := fun s c => ⟪φ 0 s c, φ 1 s c⟫_ℂ) (gc := fun s c => ⟪φ 0 s c, φc 1 s c⟫_ℂ + ⟪φc 0 s c, φ 1 s c⟫_ℂ) gw gcw fun s c => (dφ 0 s c).inner ℂ (dφ 1 s c)
  refine ⟨φ, φw, start, law, ex, fun G G0 hG => ⟨(3 * C + T * ((c₁ - c₀) * (∑ i, B i) ^ 2)) * ‖ContinuousLinearMap.id ℂ W‖ + D / G, κ₀, by positivity, k1, fun κ hκ Ψ G' so e1 e2 s₀ s₁ u v h0 h1 h2 k0 k1' k2 => ?_⟩⟩
  have κ0 : 0 < κ := one_pos.trans_le (k1.trans hκ)
  have Sc := sum_cont κ q φw
  have near := sum_near T0.le c01 (k1.trans hκ) (S := fun s c => ∑ i, tale κ (q i) (φ i) s c) Sc so.whole (bound κ) (all κ hκ Ψ G' so e1 e2) (ContinuousLinearMap.id ℂ W) h0 h1 h2 k0 k1' k2
  simp only [ContinuousLinearMap.id_apply] at near
  have f := fast κ κ0 s₀ s₁ u v h0 h1 h2 k0 k1' k2
  have c1 : Continuous fun p : ℝ × ℝ => ‖⟪φ 0 p.1 p.2, φ 1 p.1 p.2⟫_ℂ‖ ^ 2 := gw.norm.pow 2
  have c2 : Continuous fun p : ℝ × ℝ => (turn (κ * (2 * ((p.2 / q 1 + q 1 * p.1) - (p.2 / q 0 + q 0 * p.1)))) * ⟪φ 0 p.1 p.2, φ 1 p.1 p.2⟫_ℂ ^ 2).re :=
    Complex.continuous_re.comp (((Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * ((p.2 / q 1 + q 1 * p.1) - (p.2 / q 0 + q 0 * p.1)))).mul (gw.pow 2))
  have c3 : Continuous fun p : ℝ × ℝ => ‖⟪Ψ p.1 p.2, Ψ p.1 p.2⟫_ℂ - ⟪∑ i, tale κ (q i) (φ i) p.1 p.2, ∑ i, tale κ (q i) (φ i) p.1 p.2⟫_ℂ‖ := ((so.whole.inner (𝕜 := ℂ) so.whole).sub (Sc.inner (𝕜 := ℂ) Sc)).norm
  have c4 : Continuous fun p : ℝ × ℝ => ‖⟪Ψ p.1 p.2, Ψ p.1 p.2⟫_ℂ - (⟪φ 0 p.1 p.2, φ 0 p.1 p.2⟫_ℂ + ⟪φ 1 p.1 p.2, φ 1 p.1 p.2⟫_ℂ)‖ :=
    ((so.whole.inner (𝕜 := ℂ) so.whole).sub (((φw 0).inner (𝕜 := ℂ) (φw 0)).add ((φw 1).inner (𝕜 := ℂ) (φw 1)))).norm
  have le := mono (f := fun s c => 1 / G * (‖⟪φ 0 s c, φ 1 s c⟫_ℂ‖ ^ 2 + (turn (κ * (2 * ((c / q 1 + q 1 * s) - (c / q 0 + q 0 * s)))) * ⟪φ 0 s c, φ 1 s c⟫_ℂ ^ 2).re))
    (g := fun s c => ‖⟪Ψ s c, Ψ s c⟫_ℂ - ⟪∑ i, tale κ (q i) (φ i) s c, ∑ i, tale κ (q i) (φ i) s c⟫_ℂ‖ + ‖⟪Ψ s c, Ψ s c⟫_ℂ - (⟪φ 0 s c, φ 0 s c⟫_ℂ + ⟪φ 1 s c, φ 1 s c⟫_ℂ)‖) (continuous_const.mul (c1.add c2)) (c3.add c4) h1 k1' fun s hs c hc => by
      have b := fringe κ (c / q 0 + q 0 * s) (c / q 1 + q 1 * s) (φ 0 s c) (φ 1 s c) G0 (hG s ⟨h0.trans hs.1, hs.2.trans h2⟩ c ⟨k0.trans hc.1, hc.2.trans k2⟩)
      have e : ∑ i, tale κ (q i) (φ i) s c = turn (κ * (c / q 0 + q 0 * s)) • φ 0 s c + turn (κ * (c / q 1 + q 1 * s)) • φ 1 s c := by rw [Fin.sum_univ_two]; rfl
      rw [← e] at b
      beta_reduce
      rw [one_div_mul_eq_div]
      refine b.trans ?_
      rw [norm_sub_rev (⟪Ψ s c, Ψ s c⟫_ℂ) ⟪∑ i, tale κ (q i) (φ i) s c, ∑ i, tale κ (q i) (φ i) s c⟫_ℂ]
      calc _ = ‖(⟪∑ i, tale κ (q i) (φ i) s c, ∑ i, tale κ (q i) (φ i) s c⟫_ℂ - ⟪Ψ s c, Ψ s c⟫_ℂ) + (⟪Ψ s c, Ψ s c⟫_ℂ - (⟪φ 0 s c, φ 0 s c⟫_ℂ + ⟪φ 1 s c, φ 1 s c⟫_ℂ))‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
  rw [times (1 / G) fun s c => ‖⟪φ 0 s c, φ 1 s c⟫_ℂ‖ ^ 2 + (turn (κ * (2 * ((c / q 1 + q 1 * s) - (c / q 0 + q 0 * s)))) * ⟪φ 0 s c, φ 1 s c⟫_ℂ ^ 2).re,
    plus (f := fun s c => ‖⟪φ 0 s c, φ 1 s c⟫_ℂ‖ ^ 2) (g := fun s c => (turn (κ * (2 * ((c / q 1 + q 1 * s) - (c / q 0 + q 0 * s)))) * ⟪φ 0 s c, φ 1 s c⟫_ℂ ^ 2).re) c1 c2,
    plus (f := fun s c => ‖⟪Ψ s c, Ψ s c⟫_ℂ - ⟪∑ i, tale κ (q i) (φ i) s c, ∑ i, tale κ (q i) (φ i) s c⟫_ℂ‖) (g := fun s c => ‖⟪Ψ s c, Ψ s c⟫_ℂ - (⟪φ 0 s c, φ 0 s c⟫_ℂ + ⟪φ 1 s c, φ 1 s c⟫_ℂ)‖) c3 c4, mul_add] at le
  have g0 : 0 < 1 / G := by positivity
  have f' := mul_le_mul_of_nonneg_left f g0.le
  have e : 1 / G * -(D / κ) = -(D / G / κ) := by ring
  rw [e] at f'
  rw [add_div]
  linarith

#print axioms twice
#print axioms fringe
#print axioms fast_part
#print axioms sum_shows
end Sumshows
