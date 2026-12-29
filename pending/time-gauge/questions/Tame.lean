import Rescale

/- How large things are on the way of a state that is carried along. The fields spread, but never faster than the time itself. What shrinks with the size of the universe then dies out faster than every power of the time. -/
namespace Tame
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale
open scoped Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- A direction in which the fields stay. -/
def lift (d : I → ℝ) : I ⊕ K → ℝ := Sum.elim d fun _ => 0

/-- The region in which the state lives at the time `t`, seen from a place that goes along with it. -/
def Near (r t : ℝ) (y : I ⊕ K → ℝ) : Prop := (∀ i, |y (Sum.inl i)| ≤ r) ∧ ∀ k, |y (Sum.inr k)| ≤ t

/-- `F` dies out faster than every power of the time. -/
def Fast (r : ℝ) (d : I → ℝ) (F : ℝ → (I ⊕ K → ℝ) → ℂ) : Prop := ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ y, Near r t y → ‖F t (y + t • lift d)‖ ≤ C / t ^ N

/-- `F` grows at most as some power of the time. -/
def Slow (r : ℝ) (d : I → ℝ) (F : ℝ → (I ⊕ K → ℝ) → ℂ) : Prop := ∃ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ y, Near r t y → ‖F t (y + t • lift d)‖ ≤ C * t ^ N

variable {r : ℝ} {d : I → ℝ} {F G : ℝ → (I ⊕ K → ℝ) → ℂ}

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem Fast.add (h : Fast r d F) (h' : Fast r d G) : Fast r d fun t y => F t y + G t y := fun N => by
  obtain ⟨C, C0, b⟩ := h N
  obtain ⟨C', C0', b'⟩ := h' N
  refine ⟨C + C', by positivity, ?_⟩
  filter_upwards [b, b'] with t b b' y hy
  rw [add_div]; exact (norm_add_le _ _).trans (add_le_add (b y hy) (b' y hy))

theorem Fast.zero : Fast r d fun _ (_ : I ⊕ K → ℝ) => 0 := fun N => ⟨0, le_rfl, Eventually.of_forall fun t y _ => by simp⟩

theorem Fast.sum {A : Type*} (s : Finset A) {F : A → ℝ → (I ⊕ K → ℝ) → ℂ} (h : ∀ a, Fast r d (F a)) : Fast r d fun t y => ∑ a ∈ s, F a t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Fast.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem Slow.mul_fast (h : Slow r d F) (h' : Fast r d G) : Fast r d fun t y => F t y * G t y := fun N => by
  obtain ⟨M, C, C0, b⟩ := h
  obtain ⟨C', C0', b'⟩ := h' (N + M)
  refine ⟨C * C', by positivity, ?_⟩
  filter_upwards [b, b', eventually_gt_atTop 0] with t b b' t0 y hy
  rw [norm_mul]
  refine (mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [pow_add]; field_simp

theorem Fast.mul_slow (h : Fast r d F) (h' : Slow r d G) : Fast r d fun t y => F t y * G t y := by
  simp only [mul_comm (F _ _)]; exact h'.mul_fast h

theorem Slow.const (z : ℂ) : Slow r d fun _ (_ : I ⊕ K → ℝ) => z := ⟨0, ‖z‖, norm_nonneg _, Eventually.of_forall fun t y _ => by simp⟩

theorem Slow.of (C : ℝ) (h : ∀ᶠ t in atTop, ∀ y, Near r t y → ‖F t (y + t • lift d)‖ ≤ C) : Slow r d F := ⟨0, |C|, abs_nonneg _, by
  filter_upwards [h] with t h y hy
  rw [pow_zero, mul_one]; exact (h y hy).trans (le_abs_self _)⟩

theorem Slow.mul (h : Slow r d F) (h' : Slow r d G) : Slow r d fun t y => F t y * G t y := by
  obtain ⟨M, C, C0, b⟩ := h
  obtain ⟨M', C', C0', b'⟩ := h'
  refine ⟨M + M', C * C', by positivity, ?_⟩
  filter_upwards [b, b', eventually_gt_atTop 0] with t b b' t0 y hy
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) (by positivity)

theorem Slow.add (h : Slow r d F) (h' : Slow r d G) : Slow r d fun t y => F t y + G t y := by
  obtain ⟨M, C, C0, b⟩ := h
  obtain ⟨M', C', C0', b'⟩ := h'
  refine ⟨M + M', C + C', by positivity, ?_⟩
  filter_upwards [b, b', eventually_ge_atTop 1] with t b b' t1 y hy
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((b y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (Nat.le_add_right _ _)) C0)) ((b' y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (Nat.le_add_left _ _)) C0')))

theorem Slow.sum {A : Type*} (s : Finset A) {F : A → ℝ → (I ⊕ K → ℝ) → ℂ} (h : ∀ a, Slow r d (F a)) : Slow r d fun t y => ∑ a ∈ s, F a t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Slow.const 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

/-- A field is at most as large as the time. -/
theorem Slow.field (k : K) : Slow r d fun _ (y : I ⊕ K → ℝ) => (y (Sum.inr k) : ℂ) := ⟨1, 1, zero_le_one, Eventually.of_forall fun t y hy => by
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul, pow_one]
  show |y (Sum.inr k) + t * 0| ≤ t
  rw [mul_zero, add_zero]; exact hy.2 k⟩

/-- The exponential beats every power. -/
theorem beats {c : ℝ} (c0 : 0 < c) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → Real.exp (-(c * t)) ≤ C / t ^ N := by
  refine ⟨N.factorial / c ^ N, by positivity, fun t t0 => ?_⟩
  have := Real.pow_div_factorial_le_exp (c * t) (by positivity) N
  rw [Real.exp_neg, div_div, ← mul_pow, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  exact this

include r d in
/-- What dies out as an exponential dies out faster than every power. -/
theorem Fast.of {C c : ℝ} (c0 : 0 < c) (h : ∀ᶠ t in atTop, ∀ y, Near r t y → ‖F t (y + t • lift d)‖ ≤ C * Real.exp (-(c * t))) : Fast r d F := fun N => by
  obtain ⟨C', C0', b⟩ := beats c0 N
  refine ⟨|C| * C', by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with t h t0 y hy
  rw [mul_div_assoc]
  exact (h y hy).trans (mul_le_mul (le_abs_self _) (b t t0) (Real.exp_pos _).le (abs_nonneg _))

theorem low_add (y : I ⊕ K → ℝ) (t : ℝ) : low (y + t • lift d) = low y + t • d := rfl

/-- What shrinks with the sizes. -/
theorem _root_.Hubble.Grows.fast [Fintype I] [Fintype K] {f : (I → ℝ) → ℝ} {u : I → ℝ} {m v : ℝ} (h : Grows f u m) (m0 : m < 0) (v0 : 0 < v) (r : ℝ) : Fast r (v • u) fun _ (y : I ⊕ K → ℝ) => (f (low y) : ℂ) := by
  obtain ⟨T, C, C0, b⟩ := h (max r 0)
  refine Fast.of (C := C) (c := -m * v) (mul_pos (neg_pos.mpr m0) v0) ?_
  filter_upwards [eventually_ge_atTop (T / v)] with t ht y hy
  rw [low_add, smul_smul, Complex.norm_real, Real.norm_eq_abs]
  have := b (t * v) ((div_le_iff₀ v0).mp ht) (low y) ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i => (hy.1 i).trans (le_max_left _ _))
  rwa [show m * (t * v) = -(-m * v * t) by ring] at this

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- `F` and its slopes up to the order `n` grow at most as some power of the time. -/
def Mild (r : ℝ) (d : I → ℝ) : ℕ → (ℝ → (I ⊕ K → ℝ) → ℂ) → Prop
  | 0, F => Slow r d F
  | n + 1, F => Slow r d F ∧ (∀ t, Differentiable ℝ (F t)) ∧ ∀ b, Mild r d n fun t => slope b (F t)

omit [Fintype I] [Fintype K] in
theorem Mild.slow : ∀ {n : ℕ} {F : ℝ → (I ⊕ K → ℝ) → ℂ}, Mild r d n F → Slow r d F
  | 0, _, h => h
  | _ + 1, _, h => h.1

omit [Fintype I] [Fintype K] in
theorem Mild.less : ∀ {n : ℕ} {F : ℝ → (I ⊕ K → ℝ) → ℂ}, Mild r d (n + 1) F → Mild r d n F
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, h.2.1, fun b => (h.2.2 b).less⟩

theorem Mild.add : ∀ {n : ℕ} {F G : ℝ → (I ⊕ K → ℝ) → ℂ}, Mild r d n F → Mild r d n G → Mild r d n fun t y => F t y + G t y
  | 0, _, _, h, h' => Slow.add h h'
  | n + 1, F, G, h, h' => ⟨h.1.add h'.1, fun t => (h.2.1 t).add (h'.2.1 t), fun b => by
      rw [show (fun t => slope b fun y => F t y + G t y) = fun t y => slope b (F t) y + slope b (G t) y from funext fun t => funext fun y => slope_of ((slopes (h.2.1 t) b y).add (slopes (h'.2.1 t) b y))]
      exact (h.2.2 b).add (h'.2.2 b)⟩

theorem Mild.mul : ∀ {n : ℕ} {F G : ℝ → (I ⊕ K → ℝ) → ℂ}, Mild r d n F → Mild r d n G → Mild r d n fun t y => F t y * G t y
  | 0, _, _, h, h' => Slow.mul h h'
  | n + 1, F, G, h, h' => ⟨h.1.mul h'.1, fun t => (h.2.1 t).mul (h'.2.1 t), fun b => by
      rw [show (fun t => slope b fun y => F t y * G t y) = fun t y => slope b (F t) y * G t y + F t y * slope b (G t) y from funext fun t => funext fun y => by
        have := (slopes (h.2.1 t) b y).fun_mul (slopes (h'.2.1 t) b y)
        simp only [zero_smul, add_zero] at this
        exact slope_of this]
      exact ((h.2.2 b).mul h'.less).add (h.less.mul (h'.2.2 b))⟩

theorem Mild.const : ∀ (n : ℕ) (z : ℂ), Mild r d n fun _ (_ : I ⊕ K → ℝ) => z
  | 0, z => Slow.const z
  | n + 1, z => ⟨Slow.const z, fun _ => differentiable_const _, fun b => by
      rw [show (fun _ : ℝ => slope b fun _ : I ⊕ K → ℝ => z) = fun _ _ => 0 from funext fun _ => funext fun y => deriv_const _ _]
      exact Mild.const n 0⟩

theorem Mild.sum {A : Type*} (s : Finset A) {n : ℕ} {F : A → ℝ → (I ⊕ K → ℝ) → ℂ} (h : ∀ a, Mild r d n (F a)) : Mild r d n fun t y => ∑ a ∈ s, F a t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Mild.const n 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem Mild.field (k : K) : ∀ n : ℕ, Mild r d n fun _ (y : I ⊕ K → ℝ) => (y (Sum.inr k) : ℂ)
  | 0 => Slow.field k
  | n + 1 => ⟨Slow.field k, fun _ => Complex.ofRealCLM.differentiable.comp (differentiable_apply _), fun b => by
      rw [show (fun _ : ℝ => slope b fun y : I ⊕ K → ℝ => (y (Sum.inr k) : ℂ)) = fun _ _ => ((dir b (Sum.inr k) : ℝ) : ℂ) from funext fun _ => funext fun y => slope_of (coord (Sum.inr k) b y).ofReal_comp]
      exact Mild.const n _⟩

/-- The change with a size, with the fields as they are. -/
theorem Mild.way {n : ℕ} {F : ℝ → (I ⊕ K → ℝ) → ℂ} (h : Mild r d (n + 1) F) (a : K → I) (i : I) : Mild r d n fun t => way a i (F t) := by
  refine (h.2.2 _).add (Mild.sum _ fun k => ?_)
  split_ifs
  · exact (Mild.const n _).mul (((Mild.field k n).mul (h.2.2 _)).add (by simp only [div_eq_mul_inv]; exact h.less.mul (Mild.const n _)))
  · exact Mild.const n 0

#print axioms Hubble.Grows.fast
#print axioms Mild.way
end Tame
