import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- The questions of a clock come without numbers and without an order. How much two of them overlap is a fact. Nearby readings overlap the more, the closer they are. Does that fix the time? -/
namespace Ruler

variable {R : Type*}

/-- The times `t` fit the overlaps `p`. Every number is the time of a reading. Two readings overlap by more than `m` if and only if their times are closer than `d`. Among these pairs, the overlap is the
    smaller, the further apart the times are. Nothing is asked of pairs that overlap less. -/
structure Fits (p : R → R → ℝ) (m d : ℝ) (t : R → ℝ) : Prop where
  onto : Function.Surjective t
  pos : 0 < d
  near : ∀ a b, m < p a b ↔ |t a - t b| < d
  less : ∀ a b c e, m < p a b → m < p c e → (p a b < p c e ↔ |t c - t e| < |t a - t b|)

variable {p : R → R → ℝ} {m d d' : ℝ} {t t' : R → ℝ}

theorem equal (h : Fits p m d t) {a b c e : R} (x : m < p a b) (y : m < p c e) : p a b = p c e ↔ |t a - t b| = |t c - t e| := by
  have u := h.less a b c e x y; have v := h.less c e a b y x
  constructor
  · intro k
    rw [k] at u v
    exact le_antisymm (not_lt.mp fun k => lt_irrefl _ (u.mpr k)) (not_lt.mp fun k => lt_irrefl _ (v.mpr k))
  · intro k
    rw [k] at u v
    exact le_antisymm (not_lt.mp fun k => lt_irrefl _ (v.mp k)) (not_lt.mp fun k => lt_irrefl _ (u.mp k))

/-- A function that gives equal lengths to equal short lengths and keeps short lengths bounded. -/
structure Even (d d' : ℝ) (φ : ℝ → ℝ) : Prop where
  pos : 0 < d
  same : ∀ a b c e, |a - b| < d → |c - e| < d → |a - b| = |c - e| → |φ a - φ b| = |φ c - φ e|
  inj : ∀ a b, |a - b| < d → a ≠ b → φ a ≠ φ b
  bound : ∀ a b, |a - b| < d → |φ a - φ b| < d'

variable {φ : ℝ → ℝ}

theorem Even.middle (h : Even d d' φ) {a b : ℝ} (l : |a - b| < d) : φ ((a + b) / 2) = (φ a + φ b) / 2 := by
  by_cases ne : a = b
  · subst ne; simp
  · have x : |(a + b) / 2 - a| < d := by rw [abs_lt] at l ⊢; constructor <;> linarith [h.pos]
    have y : |(a + b) / 2 - b| < d := by rw [abs_lt] at l ⊢; constructor <;> linarith [h.pos]
    have e := h.same _ _ _ _ x y (by rw [show (a + b) / 2 - a = -((a + b) / 2 - b) by ring, abs_neg])
    rcases abs_eq_abs.mp e with k | k
    · exact absurd (by linarith : φ a = φ b) (h.inj a b l ne)
    · linarith

/-- A short step changes the function by the same amount everywhere. -/
theorem Even.step (h : Even d d' φ) {s : ℝ} (hs : |s| < d / 2) (x y : ℝ) : φ (x + s) - φ x = φ (y + s) - φ y := by
  have near : ∀ x y, |x - y| < d / 2 → φ (x + s) - φ x = φ (y + s) - φ y := fun x y l => by
    have a := h.middle (a := x + s) (b := y) (by rw [abs_lt] at l hs ⊢; constructor <;> linarith)
    have b := h.middle (a := x) (b := y + s) (by rw [abs_lt] at l hs ⊢; constructor <;> linarith)
    rw [show x + s + y = x + (y + s) by ring] at a
    linarith
  have d0 := h.pos
  obtain ⟨n, hn⟩ := exists_nat_gt (|y - x| / (d / 2))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have go : ∀ k : ℕ, φ (x + s) - φ x = φ (x + k * ((y - x) / n) + s) - φ (x + k * ((y - x) / n)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih]
      refine near _ _ ?_
      rw [show x + k * ((y - x) / n) - (x + ((k + 1 : ℕ) : ℝ) * ((y - x) / n)) = -((y - x) / n) by push_cast; ring, abs_neg, abs_div, abs_of_pos n0, div_lt_iff₀ n0]
      rwa [div_lt_iff₀ (by positivity), mul_comm] at hn
  have := go n
  rwa [mul_div_cancel₀ _ n0.ne', add_sub_cancel] at this

/-- Such a function is a change of the zero point, of the unit and perhaps of the direction. -/
theorem Even.straight (h : Even d d' φ) : ∃ k : ℝ, k ≠ 0 ∧ ∀ x, φ x = φ 0 + k * x := by
  have d0 := h.pos
  let g : ℝ → ℝ := fun x => φ x - φ 0
  have g0 : g 0 = 0 := by simp [g]
  have add₁ : ∀ x s, |s| < d / 2 → g (x + s) = g x + g s := fun x s hs => by have := h.step hs x 0; rw [zero_add] at this; simp only [g]; linarith
  have times : ∀ (n : ℕ) s, |s| < d / 2 → g (n * s) = n * g s := fun n s hs => by
    induction n with
    | zero => simp [g0]
    | succ n ih => push_cast; rw [add_mul, one_mul, add₁ _ _ hs, ih]; ring
  have add : ∀ x y, g (x + y) = g x + g y := fun x y => by
    obtain ⟨n, hn⟩ := exists_nat_gt ((|x| + |y|) / (d / 2))
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    rw [div_lt_iff₀ (by positivity), mul_comm] at hn
    have small : ∀ z, |z| ≤ |x| + |y| → |z / n| < d / 2 := fun z hz => by rw [abs_div, abs_of_pos n0, div_lt_iff₀ n0]; linarith
    have sx := small x (by linarith [abs_nonneg y]); have sy := small y (by linarith [abs_nonneg x]); have sxy := small (x + y) (abs_add_le _ _)
    have e : ∀ z : ℝ, |z / n| < d / 2 → g z = n * g (z / n) := fun z hz => by rw [← times n _ hz, mul_div_cancel₀ _ n0.ne']
    rw [e x sx, e y sy, e _ sxy, add_div, add₁ _ _ sy]; ring
  let A : ℝ →+ ℝ := { toFun := g, map_zero' := g0, map_add' := add }
  have nat : ∀ (n : ℕ) x, g (n * x) = n * g x := fun n x => by have := A.map_nsmul x n; simpa [A, nsmul_eq_mul] using this
  have int : ∀ (n : ℤ) x, g (n * x) = n * g x := fun n x => by have := A.map_zsmul x n; simpa [A, zsmul_eq_mul] using this
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have eN : 1 / (N : ℝ) < d := by rw [div_lt_iff₀ N0]; rw [div_lt_iff₀ d0] at hN; linarith
  have gN : g 1 = N * g (1 / N) := by rw [← nat, mul_div_cancel₀ _ N0.ne']
  have line : ∀ x, g x = g 1 * x := by
    intro x
    by_contra ne
    have p0 : 0 < |g x - g 1 * x| := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((d' + |g 1| * d) / |g x - g 1 * x|)
    have d'0 : 0 < d' := lt_of_le_of_lt (abs_nonneg _) (h.bound 0 0 (by simpa using d0))
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have big : d' + |g 1| * d < n * |g x - g 1 * x| := by rwa [div_lt_iff₀ p0] at hn
    let k : ℤ := ⌊(N : ℝ) * (n * x)⌋
    have k1 : (k : ℝ) ≤ N * (n * x) := Int.floor_le _
    have k2 : (N : ℝ) * (n * x) < k + 1 := Int.lt_floor_add_one _
    let s : ℝ := n * x - k * (1 / N)
    have Ns : N * s = N * (n * x) - k := by simp only [s]; field_simp
    have s1 : |s| < d := by
      have : N * s < N * (1 / N) := by rw [Ns, mul_div_cancel₀ _ N0.ne']; linarith
      have := lt_of_mul_lt_mul_left this N0.le
      have : 0 ≤ s := by by_contra q; push_neg at q; nlinarith
      rw [abs_of_nonneg this]; linarith
    have gs : |g s| < d' := by have := h.bound s 0 (by simpa using s1); simpa [g] using this
    have e : (n : ℝ) * (g x - g 1 * x) = g s - g 1 * s := by
      have a : g (n * x) = g s + k * g (1 / N) := by rw [← int, ← add]; congr 1; simp only [s]; ring
      rw [mul_sub, ← nat, a, gN]; simp only [s]; field_simp; ring
    have e' : n * |g x - g 1 * x| = |g s - g 1 * s| := by rw [← e, abs_mul, abs_of_pos n0]
    have : |g s - g 1 * s| ≤ d' + |g 1| * d := calc
      _ ≤ |g s| + |g 1 * s| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add gs.le (mul_le_mul_of_nonneg_left s1.le (abs_nonneg _))
    linarith
  refine ⟨g 1, fun e => ?_, fun x => by have := line x; simp only [g] at this ⊢; linarith⟩
  have := h.inj (d / 2) 0 (by rw [sub_zero, abs_of_pos (by linarith)]; linarith) (by linarith)
  exact this (sub_eq_zero.mp (by change g (d / 2) = 0; rw [line, e, zero_mul]))

/-- **The overlaps are a clock face.** If two assignments of times to the readings both fit the overlaps, they differ by the choice of the zero point, the unit and the direction, and by nothing else.
    So the order of the readings, and the ratio of any two lengths of time, are facts about the questions. -/
theorem one_time (h : Fits p m d t) (h' : Fits p m d' t') : ∃ a k : ℝ, k ≠ 0 ∧ ∀ r, t' r = a + k * t r := by
  choose s hs using h.onto
  have self : ∀ r, m < p r r := fun r => (h.near r r).mpr (by simpa using h.pos)
  have same : ∀ r r', t r = t r' → t' r = t' r' := fun r r' e => by
    have n : m < p r r' := (h.near r r').mpr (by simpa [e] using h.pos)
    have := (equal h' n (self r)).mp ((equal h n (self r)).mpr (by simp [e]))
    simpa [sub_eq_zero] using this
  have near : ∀ a b, |a - b| < d → m < p (s a) (s b) := fun a b l => (h.near _ _).mpr (by rwa [hs, hs])
  have c : Even d d' fun x => t' (s x) := ⟨h.pos,
    fun a b c e x y k => (equal h' (near _ _ x) (near _ _ y)).mp ((equal h (near _ _ x) (near _ _ y)).mpr (by rwa [hs, hs, hs, hs])),
    fun a b x ne e => by
      have := (equal h (near _ _ x) (self (s a))).mp ((equal h' (near _ _ x) (self (s a))).mpr (by simp [show t' (s a) = t' (s b) from e]))
      rw [hs, hs] at this
      exact ne (by simpa [sub_eq_zero] using this),
    fun a b x => (h'.near _ _).mp (near _ _ x)⟩
  obtain ⟨k, k0, e⟩ := c.straight
  refine ⟨t' (s 0), k, k0, fun r => ?_⟩
  rw [← e]; exact same _ _ (hs _).symm

/-- The ratio of two lengths of time is the same for all fitting times. -/
theorem ratio (h : Fits p m d t) (h' : Fits p m d' t') (a b c e : R) : (t' a - t' b) * (t c - t e) = (t' c - t' e) * (t a - t b) := by
  obtain ⟨z, k, -, j⟩ := one_time h h'
  rw [j, j, j, j]; ring

/-- A reading that lies between two others does so for all fitting times. -/
theorem between (h : Fits p m d t) (h' : Fits p m d' t') (a b c : R) : (t a - t b) * (t b - t c) > 0 ↔ (t' a - t' b) * (t' b - t' c) > 0 := by
  obtain ⟨z, k, k0, e⟩ := one_time h h'
  rw [e, e, e, show (z + k * t a - (z + k * t b)) * (z + k * t b - (z + k * t c)) = k ^ 2 * ((t a - t b) * (t b - t c)) by ring]
  exact (mul_pos_iff_of_pos_left (by positivity)).symm

/-- **Which clocks do this.** Let the overlap depend on the difference of the times only, fall at first, be continuous at zero, and stay below a number less than one from some difference on. Then the times fit. -/
theorem clocks {f : ℝ → ℝ} (even : ∀ x, f (-x) = f x) {b M : ℝ} (b0 : 0 < b) (fall : StrictAntiOn f (Set.Icc 0 b)) (cont : ContinuousAt f 0) (M1 : M < f 0) (far : ∀ x, b ≤ x → f x ≤ M) (onto : Function.Surjective t) :
    ∃ m d, Fits (fun r r' => f (t r - t r')) m d t := by
  have ab : ∀ x, f x = f |x| := fun x => by rcases abs_choice x with h | h <;> rw [h]; rw [even]
  obtain ⟨e, e0, he⟩ := Metric.continuousAt_iff.mp cont (f 0 - M) (by linarith)
  let d := min (e / 2) b
  have d0 : 0 < d := lt_min (by linarith) b0
  have fd : M < f d := by
    have := he (x := d) (by rw [Real.dist_eq, sub_zero, abs_of_pos d0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [Real.dist_eq, abs_lt] at this; linarith
  have dm : d ∈ Set.Icc 0 b := ⟨d0.le, min_le_right _ _⟩
  have near : ∀ x, f d < f x ↔ |x| < d := fun x => by
    rw [ab x]
    constructor
    · intro l; by_contra q; push_neg at q
      by_cases k : |x| ≤ b
      · exact absurd l (not_lt.mpr (fall.antitoneOn dm ⟨abs_nonneg _, k⟩ q))
      · linarith [far |x| (not_le.mp k).le]
    · intro l; exact fall ⟨abs_nonneg _, l.le.trans dm.2⟩ dm l
  refine ⟨f d, d, onto, d0, fun a b => near _, fun a b' c e x y => ?_⟩
  have x' := (near _).mp x; have y' := (near _).mp y
  rw [ab (t a - t b'), ab (t c - t e)]
  exact fall.lt_iff_gt ⟨abs_nonneg _, x'.le.trans dm.2⟩ ⟨abs_nonneg _, y'.le.trans dm.2⟩

#print axioms Even.straight
#print axioms one_time
#print axioms ratio
#print axioms between
#print axioms clocks
end Ruler
