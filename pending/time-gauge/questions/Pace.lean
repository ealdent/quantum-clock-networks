import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/- The questions of a clock come without numbers. How different two questions are is a fact. If nearby questions differ in proportion to the time between them, the differences fix the time, also for clocks that
   the rest acts on. -/
namespace Pace
open Filter Topology

variable {R : Type*}

/-- The times `t` fit the differences `p`. The difference of two questions depends on the time between them only. For short times it is proportional to the time, with the factor `k`, and only for short times is
    it small. -/
structure Fits (p : R → R → ℝ) (k : ℝ) (t : R → ℝ) : Prop where
  bij : Function.Bijective t
  pos : 0 < k
  first : ∀ ε > 0, ∃ δ > 0, ∀ a b, |t a - t b| < δ → |p a b - k * (|t a - t b|)| ≤ ε * |t a - t b|
  small : ∀ ε > 0, ∃ δ > 0, ∀ a b, p a b < δ → |t a - t b| < ε

/-- The same for a part of the times. Nothing is said about which times occur. -/
structure Part (p : R → R → ℝ) (k : ℝ) (t : R → ℝ) : Prop where
  inj : Function.Injective t
  pos : 0 < k
  first : ∀ ε > 0, ∃ δ > 0, ∀ a b, |t a - t b| < δ → |p a b - k * (|t a - t b|)| ≤ ε * |t a - t b|
  small : ∀ ε > 0, ∃ δ > 0, ∀ a b, p a b < δ → |t a - t b| < ε

variable {p : R → R → ℝ} {k k' : ℝ} {t t' : R → ℝ}

theorem Fits.part (h : Fits p k t) : Part p k t := ⟨h.bij.1, h.pos, h.first, h.small⟩

/-- Short steps of the one time are short steps of the other, in a fixed ratio. -/
theorem steps (h : Part p k t) (h' : Part p k' t') {ε : ℝ} (e0 : 0 < ε) : ∃ δ > 0, ∀ a b, |t a - t b| < δ → |k' * (|t' a - t' b|) - k * (|t a - t b|)| ≤ ε * |t a - t b| := by
  have k0 := h.pos; have k0' := h'.pos
  -- A small part of the error is allowed to each of the two comparisons.
  let η := min (k' / 2) (ε * k' / (2 * (2 * k + ε + k')))
  have η0 : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨δ₁, d₁, f₁⟩ := h.first (min (ε / 2) k) (lt_min (by linarith) k0)
  obtain ⟨δ₂, d₂, f₂⟩ := h'.first η η0
  obtain ⟨δ₃, d₃, f₃⟩ := h'.small δ₂ d₂
  refine ⟨min δ₁ (δ₃ / (2 * k)), lt_min d₁ (by positivity), fun a b l => ?_⟩
  have x0 := abs_nonneg (t a - t b)
  have a₁ := f₁ a b (l.trans_le (min_le_left _ _))
  have a₁' := a₁.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) x0)
  have a₁'' := a₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) x0)
  have up : p a b ≤ 2 * k * |t a - t b| := by have := (abs_le.mp a₁'').2; linarith
  have l' := l.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at l'
  have a₂ := f₂ a b (f₃ a b (by linarith))
  have y0 := abs_nonneg (t' a - t' b)
  have ηy : η * |t' a - t' b| ≤ ε / 2 * |t a - t b| := by
    have m : η * (2 * (2 * k + ε + k')) ≤ ε * k' := by
      have := min_le_right (k' / 2) (ε * k' / (2 * (2 * k + ε + k')))
      rwa [le_div_iff₀ (by positivity)] at this
    have y1 : k' * |t' a - t' b| ≤ 2 * k * |t a - t b| + η * |t' a - t' b| := by have := (abs_le.mp a₂).1; linarith
    by_contra c; push_neg at c
    -- `k' y ≤ 2 k x + η y` and `η (4 k + 2 ε + 2 k') ≤ ε k'` give `η y ≤ ε x / 2`.
    have i₁ : η * (k' * |t' a - t' b|) ≤ η * (2 * k * |t a - t b| + η * |t' a - t' b|) := mul_le_mul_of_nonneg_left y1 η0.le
    have η1 : η ≤ k' / 2 := min_le_left _ _
    have i₂ : η * (η * |t' a - t' b|) ≤ k' / 2 * (η * |t' a - t' b|) := mul_le_mul_of_nonneg_right η1 (by positivity)
    have i₃ : η * (2 * k) * |t a - t b| ≤ ε * k' / 2 * |t a - t b| - η * k' * |t a - t b| := by nlinarith [mul_nonneg (mul_pos η0 e0).le x0]
    have i₄ : k' / 2 * (ε / 2 * |t a - t b|) < k' / 2 * (η * |t' a - t' b|) := mul_lt_mul_of_pos_left c (by linarith)
    nlinarith [mul_nonneg (mul_pos η0 k0').le x0]
  rw [abs_le] at a₁' a₂ ⊢
  constructor <;> linarith [a₁'.1, a₁'.2, a₂.1, a₂.2]

theorem Fits.flip (h : Fits p k t) : Fits p k fun r => -t r where
  bij := (Equiv.neg ℝ).bijective.comp h.bij
  pos := h.pos
  first := fun ε e => by
    obtain ⟨δ, d, f⟩ := h.first ε e
    refine ⟨δ, d, fun a b l => ?_⟩
    rw [show -t a - -t b = -(t a - t b) by ring, abs_neg] at l ⊢
    exact f a b l
  small := fun ε e => by
    obtain ⟨δ, d, f⟩ := h.small ε e
    refine ⟨δ, d, fun a b l => ?_⟩
    rw [show -t a - -t b = -(t a - t b) by ring, abs_neg]
    exact f a b l

/-- A function whose short steps have a fixed ratio to the steps of its argument is a change of the zero point, of the unit and perhaps of the direction. -/
theorem straight {φ : ℝ → ℝ} (inj : Function.Injective φ) (k0 : 0 < k) (k0' : 0 < k') (st : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |k' * (|φ x - φ y|) - k * (|x - y|)| ≤ ε * |x - y|) :
    ∃ s : ℝ, (s = k / k' ∨ s = -(k / k')) ∧ ∀ x, φ x = φ 0 + s * x := by
  have cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => by
    rw [Metric.continuousAt_iff]
    intro ε e
    obtain ⟨δ, d, f⟩ := st k k0
    refine ⟨min δ (ε * k' / (2 * k)), lt_min d (by positivity), fun {y} l => ?_⟩
    rw [Real.dist_eq] at l ⊢
    have a := (abs_le.mp (f y x (l.trans_le (min_le_left _ _)))).2
    have b := l.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at b
    have : k' * |φ y - φ x| < k' * ε := by linarith
    exact lt_of_mul_lt_mul_left this k0'.le
  have up : ∀ {φ : ℝ → ℝ}, StrictMono φ → (∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |k' * (|φ x - φ y|) - k * (|x - y|)| ≤ ε * |x - y|) → ∀ x, φ x = φ 0 + k / k' * x := fun {φ} mono st x => by
    have d : ∀ x, HasDerivAt φ (k / k') x := fun x => by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε e
      obtain ⟨δ, d, f⟩ := st (ε * k') (by positivity)
      filter_upwards [Metric.ball_mem_nhds x d] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have g := f y x hy
      -- Both steps go the same way.
      have e₁ : |k' * (|φ y - φ x|) - k * (|y - x|)| = |k' * (φ y - φ x) - k * (y - x)| := by
        rcases le_total x y with l | l
        · rw [abs_of_nonneg (sub_nonneg.mpr l), abs_of_nonneg (sub_nonneg.mpr (mono.monotone l))]
        · rw [abs_of_nonpos (sub_nonpos.mpr l), abs_of_nonpos (sub_nonpos.mpr (mono.monotone l)), ← abs_neg]; congr 1; ring
      rw [e₁, show k' * (φ y - φ x) - k * (y - x) = k' * (φ y - φ x - (y - x) * (k / k')) by field_simp, abs_mul, abs_of_pos k0'] at g
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
      exact le_of_mul_le_mul_left (by linarith) k0'
    have z : ∀ x, HasDerivAt (fun x => φ x - k / k' * x) 0 x := fun x => by
      have := (d x).sub ((hasDerivAt_id x).const_mul (k / k'))
      simpa using this
    have := is_const_of_deriv_eq_zero (fun x => (z x).differentiableAt) (fun x => (z x).deriv) x 0
    simp only [mul_zero, sub_zero] at this
    linarith
  rcases cont.strictMono_of_inj inj with mono | anti
  · exact ⟨_, Or.inl rfl, up mono st⟩
  · refine ⟨_, Or.inr rfl, fun x => ?_⟩
    have := up (φ := fun x => -φ x) (fun _ _ l => neg_lt_neg (anti l)) (fun ε e => by
      obtain ⟨δ, d, f⟩ := st ε e
      refine ⟨δ, d, fun x y l => ?_⟩
      rw [show -φ x - -φ y = -(φ x - φ y) by ring, abs_neg]
      exact f x y l) x
    linarith

/-- **The questions fix the time, whatever the clock and the rest do to each other.** If two assignments of times both fit the differences of the questions, they differ by the choice of the zero point, the unit and
    the direction, and by nothing else. The unit is fixed by the pace `k` at which the questions change. -/
theorem one_time (h : Fits p k t) (h' : Fits p k' t') : ∃ a s : ℝ, (s = k / k' ∨ s = -(k / k')) ∧ ∀ r, t' r = a + s * t r := by
  let e := Equiv.ofBijective t h.bij
  have te : ∀ x, t (e.symm x) = x := fun x => e.apply_symm_apply x
  obtain ⟨s, hs, f⟩ := straight (φ := fun x => t' (e.symm x)) (h'.bij.1.comp e.symm.injective) h.pos h'.pos fun ε e0 => by
    obtain ⟨δ, d, f⟩ := steps h.part h'.part e0
    refine ⟨δ, d, fun x y l => ?_⟩
    have := f (e.symm x) (e.symm y) (by rwa [te, te])
    rwa [te, te] at this
  refine ⟨t' (e.symm 0), s, hs, fun r => ?_⟩
  have := f (t r)
  rwa [show e.symm (t r) = r from e.symm_apply_apply r] at this

/-- The ratio of two lengths of time is a fact about the questions. -/
theorem ratio (h : Fits p k t) (h' : Fits p k' t') (a b c d : R) : (t' a - t' b) * (t c - t d) = (t' c - t' d) * (t a - t b) := by
  obtain ⟨z, s, -, e⟩ := one_time h h'
  rw [e, e, e, e]; ring

/-- **Which clocks do this.** All whose questions are moved by a symmetry, change smoothly, and never come back close to an earlier question. Here `A` is the space of operators on the universe and `E t` the
    question that belongs to the time `t`. -/
theorem clocks {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {E : ℝ → A} {E' : A} (d : HasDerivAt E E' 0) (ne : E' ≠ 0) (moved : ∀ x y, ‖E x - E y‖ = ‖E (x - y) - E 0‖)
    (away : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖E x - E 0‖ < δ → |x| < ε) (bij : Function.Bijective t) : Fits (fun a b => ‖E (t a) - E (t b)‖) ‖E'‖ t where
  bij := bij
  pos := norm_pos_iff.mpr ne
  first ε e := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at d
    obtain ⟨δ, d0, f⟩ := Metric.eventually_nhds_iff.mp (d e)
    refine ⟨δ, d0, fun a b l => ?_⟩
    have := f (y := t a - t b) (by rwa [Real.dist_eq, sub_zero])
    rw [sub_zero, Real.norm_eq_abs] at this
    have n : ‖E'‖ * |t a - t b| = ‖(t a - t b) • E'‖ := by rw [norm_smul, Real.norm_eq_abs, mul_comm]
    rw [moved, n]
    exact (abs_norm_sub_norm_le _ _).trans this
  small ε e := by
    obtain ⟨δ, d0, f⟩ := away ε e
    exact ⟨δ, d0, fun a b l => f _ (by rwa [moved] at l)⟩

#print axioms steps
#print axioms straight
#print axioms one_time
#print axioms ratio
#print axioms clocks
end Pace
