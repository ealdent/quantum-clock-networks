import ColouredCubicDyadic
import Mathlib.Analysis.PSeries

/-! # Sharp power and logarithm thresholds in three spatial dimensions -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


private def seq (q s : ℝ) (n : ℕ) := q^n * ((n:ℝ)+1)^(-s)

private theorem ratio {q : ℝ} (hq : 0 < q) (s : ℝ) :
    Tendsto (fun n => ‖seq q s (n+1)‖ / ‖seq q s n‖) atTop (𝓝 q) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)).rpow_const
    (p := -s) (Or.inl (by norm_num))).const_mul q
  rw [add_zero,Real.one_rpow,mul_one] at h
  apply h.congr'
  filter_upwards with n
  have p (j : ℕ) : 0 < seq q s j := by unfold seq; positivity
  rw [Real.norm_of_nonneg (p _).le,Real.norm_of_nonneg (p _).le,seq,seq,
    Nat.cast_succ,pow_succ]
  rw [show 1+1/((n:ℝ)+1) = ((n:ℝ)+1+1)/(n+1) by field_simp,
    Real.div_rpow (by positivity) (by positivity)]
  field_simp

theorem series_test {q : ℝ} (hq : 0 < q) (s : ℝ) :
    Summable (fun n : ℕ => q^n * ((n:ℝ)+1)^(-s)) ↔ q < 1 ∨ q = 1 ∧ 1 < s := by
  rcases lt_trichotomy q 1 with h|h|h
  · exact iff_of_true (summable_of_ratio_test_tendsto_lt_one h
      (Eventually.of_forall fun n => by positivity) (ratio hq s)) (.inl h)
  · subst q
    simpa only [one_pow,one_mul,lt_self_iff_false,false_or,true_and,one_div,
      fun n : ℕ => Real.rpow_neg (show 0 ≤ (n:ℝ)+1 by positivity) s,
      fun n : ℕ => abs_of_pos (by positivity : 0 < (n:ℝ)+1)] using
      Real.summable_one_div_nat_add_rpow 1 s
  · exact iff_of_false (not_summable_of_ratio_test_tendsto_gt_one h (ratio hq s))
      (by rintro (e|⟨e,_⟩) <;> linarith)

def tailWeight (d s : ℝ) (n : ℕ) : ℝ := d^n * ((n:ℝ)+1)^(-s)

def dyadic (r d s : ℝ) (p : Pair) : ℝ := raw r p * tailWeight d s (shell p)

theorem dyadic_nonneg {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (s : ℝ) (p : Pair) :
    0 ≤ dyadic r d s p := mul_nonneg (raw_nonneg hr p) (by unfold tailWeight; positivity)

private theorem regroup (r d s : ℝ) (n : ℕ) :
    (64*r^3)^n * tailWeight d s n = (64*r^3*d)^n * ((n:ℝ)+1)^(-s) := by
  rw [mul_pow (64*r^3),mul_assoc,tailWeight]

theorem dyadic_test {r d : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (s : ℝ) :
    Summable (dyadic r d s) ↔ 64*r^3*d < 1 ∨ 64*r^3*d = 1 ∧ 1 < s := by
  have hw (n : ℕ) : 0 ≤ tailWeight d s n := by unfold tailWeight; positivity
  constructor
  · intro hs
    have h := necessary hr.le hr' hw hs
    simp only [regroup] at h
    exact (series_test (by positivity : 0 < 64*r^3*d) s).mp h
  · intro he
    let t := max r (1/5)
    have hrt : r ≤ t := le_max_left _ _
    have h : 1 < 8*t := by have := (le_max_right r (1/5)); unfold t; linarith
    have ht : 0 < t := hr.trans_le hrt
    have hq : 64*t^3*d < 1 ∨ 64*t^3*d = 1 ∧ 1 < s := by
      by_cases e : 1/5 ≤ r
      · rwa [show t = r from max_eq_left e]
      · left
        rw [show t = 1/5 from max_eq_right (le_of_not_ge e)]
        linarith
    have hsum : Summable (fun n : ℕ => (64*t^3)^n * tailWeight d s n) := by
      simp only [regroup]
      exact (series_test (by positivity) s).mpr hq
    refine (sufficient h hw hsum).of_nonneg_of_le (dyadic_nonneg hr.le hd.le s) ?_
    intro p
    apply mul_le_mul_of_nonneg_right _ (hw _)
    unfold raw
    gcongr

/-- a measures covariance decay, b measures amplitude decay in total
frequency, and s measures extra amplitude decay in its logarithm. -/
def critical (a b s : ℝ) : Prop := 6 < 3*a+2*b ∨ 3*a+2*b = 6 ∧ 1/2 < s

def model (a b s : ℝ) := dyadic ((2:ℝ)^(-a)) ((2:ℝ)^(-(2*b))) (2*s)

theorem model_test {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    Summable (model a b s) ↔ critical a b s := by
  have he : 64 * ((2:ℝ)^(-a))^3 * (2:ℝ)^(-(2*b)) = (2:ℝ)^(6-3*a-2*b) := by
    rw [←Real.rpow_mul_natCast (by norm_num),show (64:ℝ) = 2^(6:ℝ) by norm_num,
      ←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [model,dyadic_test (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)),he,critical]
  have h₁ (x : ℝ) : (2:ℝ)^x < 1 ↔ x < 0 := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2) (y:=x) (z:=0))
  have h₂ (x : ℝ) : (2:ℝ)^x = 1 ↔ x = 0 := by
    constructor
    · intro h
      rcases lt_trichotomy x 0 with h'|h'|h'
      · exact False.elim ((h₁ _ |>.mpr h').ne h)
      · exact h'
      · have u := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h'
        rw [Real.rpow_zero,h] at u
        exact False.elim (lt_irrefl _ u)
    · rintro rfl; rw [Real.rpow_zero]
  rw [h₁,h₂]
  exact or_congr (by constructor <;> intro <;> linarith)
    (and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith))

#print axioms series_test
#print axioms dyadic_test
#print axioms model_test
end ADM.Quantum.HalfFock.ColouredCubic
