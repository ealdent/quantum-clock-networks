import Frontiers.clock_record_time.extensions.Instrument
import Frontiers.clock_record_time.extensions.Calibrated

/-! Calibrate both four-label readers. The score-average comparison
requires no coupling between the two output states. -/
namespace PairedTest
open Finset SectorTest
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def unread (K : I → I → I → ℂ) (ir ks : I × I) : ℂ :=
  ∑ j, ∑ c, result K (j,c) ir * star (result K (j,c) ks)

/-- The two quantum outputs have the required common unread marginal:
the uniform mixture on paired probe/reference labels. -/
theorem marginal [Nonempty I] {K : I → I → I → ℂ} (ok : Complete K) (i r k s : I) :
    unread K (i,r) (k,s) =
      if i = r ∧ k = s ∧ i = k then ((1 / d I : ℝ) : ℂ) else 0 := by
  by_cases h : i = r
  · by_cases g : k = s
    · have term (j c : I) : result K (j,c) (i,r) * star (result K (j,c) (k,s)) =
          ((z I^2 : ℝ) : ℂ) * (star (K j c k) * K j c i) := by
        simp only [result, h, g, if_true, star_mul, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_pow]
        ring
      rw [unread]
      simp only [term, ← mul_sum, ok k i, scaled]
      by_cases e : k = i
      · simp [h, g, h.symm.trans (e.symm.trans g)]
      · simp only [h, g, true_and, if_neg (show s ≠ r by subst r s; exact e),
          if_neg (show r ≠ s by subst r s; exact Ne.symm e), mul_zero]
    · simp [unread, result, g]
  · simp [unread, result, h]

/-- The retention probability for this clock-only construction is
independent of which input was copied. -/
theorem input_independent [Nonempty I] {w : I → I → ℂ} (flat : Flat w)
    (a b : ℝ) (φ : I → ℂ) (unit : ∑ i, ‖φ i‖^2 = 1) :
    ∑ j, ∑ i, ‖kraus w a b j i i * φ i‖^2 = a^2 := by
  have term (j i : I) : ‖kraus w a b j i i * φ i‖^2 = z I^2 * a^2 * ‖φ i‖^2 := by
    simp only [kraus, coeff, if_true, norm_mul, norm_star, flat j i, mul_one]
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [term, ← mul_sum, unit, mul_one, sum_const, card_univ, nsmul_eq_mul]
  change z I^2 * (d I * a^2) = a^2
  rw [← mul_assoc, mul_comm _ (d I), dsq, one_mul]

open ReaderArchive (Label row phase)
open ClockRead (grid cycleA)

def reading (a : Bool) (j i : Label) : ℂ := phase (row a j) i

theorem four : d Label = 4 := by norm_num [d, Label]

theorem flat_table (a : Bool) : Flat (reading a) := by
  intro j i
  simp [reading, phase, apply_ite norm]

set_option maxHeartbeats 600000 in
theorem orthogonal_table (a : Bool) : Orthogonal (reading a) := by
  rintro ⟨r,t⟩ ⟨s,u⟩
  rw [four]
  cases a <;> cases r <;> cases s <;> fin_cases t <;> fin_cases u <;>
    norm_num [reading, phase, row, grid, cycleA, Fintype.sum_prod_type, Fin.sum_univ_two,
      pow_succ, Complex.I_mul_I, Complex.star_def, show (2*2 : Fin 4) = 0 by decide,
      show (2*3 : Fin 4) = 2 by decide]

def threshold : ℝ := (6 + Real.sqrt 2) / 8

def loss : ℝ := 1 - bound (1/4) threshold

theorem threshold_range : 0.92677669529 < threshold ∧ threshold < 0.92677669530 := by
  unfold threshold
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have lo : 1.41421356237 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hi : Real.sqrt 2 < 1.41421356238 := by nlinarith
  constructor <;> linarith

theorem loss_range : 0.48778639 < loss ∧ loss < 0.48778640 := by
  obtain ⟨l,h⟩ := threshold_range
  have a : 0.4813462099 < Real.sqrt (1/4 * threshold) ∧
      Real.sqrt (1/4 * threshold) < 0.4813462100 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt (by linarith) (by norm_num)]
    constructor <;> linarith
  have b : 0.2343447855 < Real.sqrt ((1-1/4)*(1-threshold)) ∧
      Real.sqrt ((1-1/4)*(1-threshold)) < 0.2343447857 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt (by linarith) (by norm_num)]
    constructor <;> linarith
  unfold loss bound
  have lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.4813462099 + 0.2343447855)
    (add_le_add a.1.le b.1.le) 2
  have hi := pow_le_pow_left₀ (by positivity) (add_le_add a.2.le b.2.le) 2
  constructor <;> linarith

theorem each_setting (a : Bool) {F : ℝ} (hF : F ∈ Set.Icc (1/4 : ℝ) 1) :
    ∃ K, Complete K ∧ UnitOutput (result K) ∧
      survival Prod.snd (result K) = bound (1 / 4) F ∧
      score (reading a) Prod.fst (result K) = F := by
  have h : 1 / d Label = 1 / 4 := by rw [four]
  simpa only [h] using optimum (flat_table a) (orthogonal_table a) (by rw [four]; norm_num)
    (show F ∈ Set.Icc (1 / d Label) 1 from h ▸ hF)

variable {E : Type*} [Fintype E]

theorem price_at_threshold {a : Bool} {j c : E → Label} {x : E → Label × Label → ℂ}
    (unit : UnitOutput x) (enough : threshold ≤ score (reading a) j x) :
    loss ≤ 1 - survival c x := by
  have base : 1 / d Label ≤ threshold := by rw [four]; linarith [threshold_range.1]
  have r := survival_le (flat_table a) j c unit base enough
  rw [four] at r
  exact sub_le_sub_left r _

theorem beats_threshold {a : Bool} {j c : E → Label} {x : E → Label × Label → ℂ}
    (unit : UnitOutput x) (better : threshold < score (reading a) j x) :
    loss < 1 - survival c x := by
  obtain ⟨l,h⟩ := threshold_range
  have base : 1 / d Label ≤ threshold := by rw [four]; linarith
  have r := survival_le (flat_table a) j c unit (base.trans better.le) le_rfl
  rw [four] at r base
  have hp : (1 : ℝ) / 4 ≤ 1 := by norm_num
  have hp0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 := (score_le (flat_table a) j c unit).trans
    (unit_interval baseline.1 baseline.2 (survival_mem c unit).1 (survival_mem c unit).2).2
  by_contra! bad
  have h2 : (1 : ℝ) / 4 ≤ bound (1/4) threshold := by
    have z := loss_range.2
    unfold loss at z
    linarith
  unfold loss at bad
  have v := inverse hp0 hp h2 (hp0.trans (base.trans better.le)) h1
    (le_trans (show bound (1/4) threshold ≤ survival c x from by linarith) r)
  rw [involution hp0 base (by linarith)] at v
  exact better.not_ge v

theorem above_mean {j c k r : E → Label} {x y : E → Label × Label → ℂ}
    (hx : UnitOutput x) (hy : UnitOutput y)
    (better : threshold < (score (reading true) j x + score (reading false) k y) / 2) :
    loss < 1 - survival c x ∨ loss < 1 - survival r y := by
  by_cases hi : threshold < score (reading true) j x
  · exact Or.inl (beats_threshold hx hi)
  · exact Or.inr (beats_threshold hy (by linarith))

end
end PairedTest
