import ModularTime.GainMass

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


/-- Exact scalar consequences of a stationary test. Energy is measured
relative to the input, in inverse units of the chosen time window. -/
structure Data (μ : Measure ℝ) (p : ℝ) (d e : ℝ → ℝ) : Prop where
  prob : 0 ≤ p
  mass : μ.real univ = p*(1-p)
  mismatch : ∀ t, d t = 2*p-2*even μ p t
  cont : Continuous e
  pos : ∀ t, 0 ≤ e t
  bound : ∀ t, (odd μ t)^2 ≤ p * e t

def score (d e : ℝ → ℝ) := mismatches d - avg e / top^2

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ} {d e : ℝ → ℝ}

theorem Data.read (h : Data μ p d e) : mismatches d = captured μ := capture h.mismatch

theorem Data.first (h : Data μ p d e) :
    (top * ∫ x, gain x ∂μ)^2 ≤ p * avg e := by
  rw [← odd_avg,← avg_mul]
  exact (avg_square odd_cont).trans (avg_le (odd_cont.pow 2) (continuous_const.mul h.cont) h.bound)

theorem Data.absolute (h : Data μ p d e) :
    |∫ x, gain x ∂μ| ≤ √(p * avg e)/top := by
  rw [le_div_iff₀ top_pos,mul_comm,← abs_of_pos top_pos,← abs_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h.first)

theorem Data.both (h : Data μ p d e) :
    max 0 ((mismatches d - √(p * avg e)/top)/2) ≤ min (positive μ) (negative μ) := by
  rw [h.read]
  refine max_le (le_min measureReal_nonneg measureReal_nonneg) (le_min ?_ ?_)
  · linarith [right_mass μ,(abs_le.mp h.absolute).1]
  linarith [left_mass μ,(abs_le.mp h.absolute).2]

theorem side_sum (μ : Measure ℝ) [IsFiniteMeasure μ] :
    positive μ + negative μ ≤ μ.real univ := by
  have u : Disjoint (Ioi (0:ℝ)) (Iio 0) :=
    disjoint_left.mpr fun x h k => lt_asymm (show 0 < x from h) k
  rw [positive,negative,← measureReal_union u measurableSet_Iio]
  exact measureReal_mono (subset_univ _)

theorem Data.upper (h : Data μ p d e) :
    score d e ≤ mismatches d ∧ mismatches d ≤ p*(1-p) ∧ p*(1-p) ≤ 1/4 := by
  refine ⟨sub_le_self _ (div_nonneg (avg_nonneg h.pos) (sq_nonneg _)),?_,?_⟩
  · rw [h.read,← h.mass]
    exact captured_le _
  nlinarith [sq_nonneg (p-1/2)]

theorem Data.gap (h : Data μ p d e) (one : positive μ = 0 ∨ negative μ = 0) :
    (mismatches d)^2 ≤ p * (avg e / top^2) := by
  have k : mismatches d ≤ √(p * avg e)/top := by
    have v := (le_max_right _ _).trans h.both
    rcases one with a|a
    · linarith [(le_min_iff.mp v).1]
    linarith [(le_min_iff.mp v).2]
  have z : 0 ≤ mismatches d := h.read.symm ▸ captured_pos μ
  have u := pow_le_pow_left₀ z k 2
  rwa [div_pow,Real.sq_sqrt (mul_nonneg h.prob (avg_nonneg h.pos)),mul_div_assoc] at u


end ModularTime.SpectrumTest

