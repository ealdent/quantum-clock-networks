import Lightforce

/- **How often the field is strong.** In `Lightforce` the mean square of the field was computed. A mean can come from very few cases with a very strong field. Here this is excluded. The fourth power of the field has a mean that is at most a fixed number times the mean square of the number of all quanta (`fourth`). So the field is at least `y` with a chance that is written down, for every `y` whose square is below the mean square (`often`). -/
namespace Forceoften
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
open Portrait (area)
open Asklight (seen)
open Pairsums Lightforce

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {Φ : (κ →₀ ℕ) → W}

omit [DecidableEq κ] [CompleteSpace W] in
theorem mix_len {u : (κ →₀ ℕ) → W} (tame : Tame u) (r : κ → ℝ) {B : ℝ} (h : ∀ k, len (up k u) ≤ B) : len (mix r u) ≤ (∑ k, |r k|) * B := by
  refine (len_sum _ fun k => (tame.up k).smul _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [len_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

omit [DecidableEq κ] [CompleteSpace W] in
/-- Two quanta more, each shared by all waves. -/
theorem mix_twice (tame : Tame Φ) (r : κ → ℝ) : len (mix r (mix r Φ)) ≤ (∑ k, |r k|) * ((∑ k, |r k|) * √(2 * much 2 Φ)) := by
  refine mix_len (mix_tame tame r) r fun k => ?_
  have e : up k (mix r Φ) = mix r (up k Φ) := by
    rw [mix, mix, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
    congr 1
    funext n
    simp only [up_at]
    by_cases h : k = l
    · rw [h]
    · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h), tsub_zero, tsub_zero, smul_comm, tsub_right_comm]
  rw [e]
  refine mix_len (tame.up k) r fun l => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [← much_zero]
  have a := much_up (p := 0) ((tame.up k) 1) l
  have b := much_up (p := 1) (tame 2) k
  rw [pow_zero, one_mul] at a
  rw [pow_one] at b
  exact a.trans b

/-- **The mean of the fourth power of the field.** -/
theorem fourth (tame : Tame Φ) (r : κ → ℝ) : Integrable (fun z => field r z ^ 4 * ‖seen Φ z‖ ^ 2) (area κ) ∧ ∫ z, field r z ^ 4 * ‖seen Φ z‖ ^ 2 ∂(area κ) ≤ 32 * (∑ k, |r k|) ^ 4 * much 2 Φ := by
  have t2 := mix_tame (mix_tame tame r) r
  have m2 := Asklight.seen_norm t2.sq
  have m0 := (Asklight.seen_norm tame.sq).1
  have i2 := (m2.1.integrable_norm_pow two_ne_zero).const_mul 16
  have flows : Continuous (field (κ := κ) r) := by
    unfold field felt
    fun_prop
  have le : ∀ z, field r z ^ 4 * ‖seen Φ z‖ ^ 2 ≤ 16 * ‖seen (mix r (mix r Φ)) z‖ ^ 2 := fun z => by
    rw [seen_mix (mix_tame tame r), seen_mix tame, norm_smul, norm_smul, RCLike.norm_conj, field]
    have a := Complex.abs_re_le_norm (felt r z)
    have b := pow_le_pow_left₀ (abs_nonneg _) a 4
    rw [Even.pow_abs (by decide)] at b
    have c := mul_le_mul_of_nonneg_right b (sq_nonneg ‖seen Φ z‖)
    calc _ = 16 * ((felt r z).re ^ 4 * ‖seen Φ z‖ ^ 2) := by ring
      _ ≤ 16 * (‖felt r z‖ ^ 4 * ‖seen Φ z‖ ^ 2) := by linarith
      _ = _ := by ring
  have i := i2.mono' (((flows.pow 4).aestronglyMeasurable).mul (m0.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun z => by
    show ‖field r z ^ 4 * ‖seen Φ z‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _))]
    exact le z)
  refine ⟨i, (integral_mono i i2 le).trans ?_⟩
  rw [integral_const_mul, m2.2, ← len_sq]
  have l := pow_le_pow_left₀ (len_nonneg _) (mix_twice tame r) 2
  have q : √(2 * much 2 Φ) ^ 2 = 2 * much 2 Φ := Real.sq_sqrt (mul_nonneg zero_le_two (much_nonneg _ _))
  calc _ ≤ 16 * ((∑ k, |r k|) * ((∑ k, |r k|) * √(2 * much 2 Φ))) ^ 2 := by linarith
    _ = 16 * (∑ k, |r k|) ^ 4 * √(2 * much 2 Φ) ^ 2 := by ring
    _ = _ := by rw [q]; ring

/-- The numbers for the next theorem. -/
theorem balance {a M P : ℝ} (P0 : 0 ≤ P) (M0 : 0 ≤ M) (h : ∀ s : ℝ, 0 < s → a ≤ (M / s + s * P) / 2) (a0 : 0 < a) : a ^ 2 ≤ M * P := by
  rcases M0.eq_or_lt with z | M0
  · have k := h (a / (P + 1)) (by positivity)
    rw [← z, zero_div, zero_add] at k
    have : a / (P + 1) * P ≤ a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have k := h (M / a) (by positivity)
    rw [div_div_cancel₀ M0.ne'] at k
    have e : M / a * P * a = M * P := by field_simp
    nlinarith

/-- **The field is strong with a chance that is written down.** `m` is the mean square of the field, and `y ^ 2` is smaller than `m`. The state has the length one. Then the light is found with a field of at least `y` with a chance of at least `(m - y ^ 2) ^ 2 / (32 * (∑ |r k|) ^ 4 * much 2 Φ)`. -/
theorem often (tame : Tame Φ) (one : len Φ = 1) (r : κ → ℝ) {y : ℝ} (hy : y ^ 2 < ∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ)) :
    (∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) - y ^ 2) ^ 2 ≤ 32 * (∑ k, |r k|) ^ 4 * much 2 Φ * ∫ z in {z | y ≤ |field r z|}, ‖seen Φ z‖ ^ 2 ∂(area κ) := by
  have flows : Continuous (field (κ := κ) r) := by
    unfold field felt
    fun_prop
  have G : MeasurableSet {z : κ → ℂ | y ≤ |field r z|} := (isClosed_le continuous_const flows.abs).measurableSet
  have m0 := Asklight.seen_norm tame.sq
  have i0 := m0.1.integrable_norm_pow two_ne_zero
  have i2 := (field_overlaps tame r).1
  obtain ⟨i4, le4⟩ := fourth tame r
  have whole : ∫ z, ‖seen Φ z‖ ^ 2 ∂(area κ) = 1 := by rw [m0.2, ← len_sq, one, one_pow]
  refine balance (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (by positivity) (much_nonneg _ _)) (fun s s0 => ?_) (sub_pos.mpr hy)
  have iG := i0.indicator G
  have point : ∀ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ≤ y ^ 2 * ‖seen Φ z‖ ^ 2 + (1 / (2 * s) * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) + s / 2 * {z | y ≤ |field r z|}.indicator (fun z => ‖seen Φ z‖ ^ 2) z) := fun z => by
    have p := sq_nonneg ‖seen Φ z‖
    have p4 : 0 ≤ field r z ^ 4 := Even.pow_nonneg (by decide) _
    by_cases h : z ∈ {z | y ≤ |field r z|}
    · rw [Set.indicator_of_mem h]
      have q : 0 ≤ (field r z ^ 2 - s) ^ 2 / (2 * s) * ‖seen Φ z‖ ^ 2 := by positivity
      have e : (field r z ^ 2 - s) ^ 2 / (2 * s) = 1 / (2 * s) * field r z ^ 4 + s / 2 - field r z ^ 2 := by field_simp; ring
      rw [e] at q
      nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg ‖seen Φ z‖)]
    · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      have lt : |field r z| < y := not_le.mp h
      have k := pow_le_pow_left₀ (abs_nonneg _) lt.le 2
      rw [sq_abs] at k
      have := mul_le_mul_of_nonneg_right k (sq_nonneg ‖seen Φ z‖)
      have : 0 ≤ 1 / (2 * s) * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) := by positivity
      linarith
  have ia := i0.const_mul (y ^ 2)
  have ib := i4.const_mul (1 / (2 * s))
  have ic := iG.const_mul (s / 2)
  have ibc : Integrable (fun z => 1 / (2 * s) * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) + s / 2 * {z | y ≤ |field r z|}.indicator (fun z => ‖seen Φ z‖ ^ 2) z) (area κ) := ib.add ic
  have k := integral_mono i2 (ia.add ibc) point
  have e : ∫ z, (y ^ 2 * ‖seen Φ z‖ ^ 2 + (1 / (2 * s) * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) + s / 2 * {z | y ≤ |field r z|}.indicator (fun z => ‖seen Φ z‖ ^ 2) z)) ∂(area κ) = y ^ 2 + (1 / (2 * s) * ∫ z, field r z ^ 4 * ‖seen Φ z‖ ^ 2 ∂(area κ) + s / 2 * ∫ z in {z | y ≤ |field r z|}, ‖seen Φ z‖ ^ 2 ∂(area κ)) := by
    rw [integral_add ia ibc, integral_add ib ic, integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator G, whole, mul_one]
  have k' := k.trans_eq e
  have l := mul_le_mul_of_nonneg_left le4 (by positivity : 0 ≤ 1 / (2 * s))
  have e2 : 1 / (2 * s) * (32 * (∑ k, |r k|) ^ 4 * much 2 Φ) = 32 * (∑ k, |r k|) ^ 4 * much 2 Φ / s / 2 := by field_simp
  linarith

#print axioms mix_len
#print axioms mix_twice
#print axioms fourth
#print axioms balance
#print axioms often
end Forceoften
