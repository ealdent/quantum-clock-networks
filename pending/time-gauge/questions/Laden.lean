import Massive

/- Time in a universe with a positive cosmological constant and heavy fields that act on each other. Which interactions are weak enough? All that are at least of the third order in the fields, and all that thin out faster than the volume grows. -/
namespace Laden
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Tame Mass Heavy Residue Extent Massive
open scoped Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {a : K → I} {A : Finset I}

/-- **A weak energy.** As long as all fields are at most one, it is at most a sum of terms. Each is a function of the sizes and the other quantities that grows as the power `q` of the size, times powers `N` of the fields. When the universe grows, every field shrinks as the power `3 / 2` of the size, and there have to be enough fields in every term for it to die out. -/
def Weak (A : Finset I) (Y : (I ⊕ K → ℝ) → ℝ) : Prop := ∃ (B : Type) (_ : Fintype B) (C : B → (I → ℝ) → ℝ) (q : B → ℝ) (N : B → K → ℕ), (∀ b, Grows (C b) (up A) (q b)) ∧ (∀ b, q b < 3 / 2 * ∑ k, (N b k : ℝ)) ∧
  ∀ x, (∀ k, |x (Sum.inr k)| ≤ 1) → |Y x| ≤ ∑ b, C b (low x) * ∏ k, |x (Sum.inr k)| ^ N b k

omit [DecidableEq K] in
theorem Weak.add {Y Z : (I ⊕ K → ℝ) → ℝ} (h : Weak A Y) (h' : Weak A Z) : Weak A fun x => Y x + Z x := by
  obtain ⟨B, _, C, q, N, g, l, b⟩ := h
  obtain ⟨B', _, C', q', N', g', l', b'⟩ := h'
  refine ⟨B ⊕ B', inferInstance, Sum.elim C C', Sum.elim q q', Sum.elim N N', fun b => by rcases b with b | b; exacts [g b, g' b], fun b => by rcases b with b | b; exacts [l b, l' b], fun x hx => ?_⟩
  rw [Fintype.sum_sum_type]
  exact (abs_add_le _ _).trans (add_le_add (b x hx) (b' x hx))

omit [DecidableEq K] in
theorem Weak.zero : Weak A fun _ : I ⊕ K → ℝ => 0 := ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun b => b.elim, fun b => b.elim, fun x _ => by simp⟩

omit [DecidableEq K] in
theorem Weak.sum {B : Type*} (s : Finset B) {Y : B → (I ⊕ K → ℝ) → ℝ} (h : ∀ b, Weak A (Y b)) : Weak A fun x => ∑ b ∈ s, Y b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Weak.zero
  | insert b s hb ih => simp only [Finset.sum_insert hb]; exact (h b).add ih

omit [DecidableEq K] in
/-- One term. -/
theorem Weak.of {Y : (I ⊕ K → ℝ) → ℝ} {C : (I → ℝ) → ℝ} {q : ℝ} (g : Grows C (up A) q) (N : K → ℕ) (l : q < 3 / 2 * ∑ k, (N k : ℝ)) (b : ∀ x, (∀ k, |x (Sum.inr k)| ≤ 1) → |Y x| ≤ C (low x) * ∏ k, |x (Sum.inr k)| ^ N k) : Weak A Y :=
  ⟨Unit, inferInstance, fun _ => C, fun _ => q, fun _ => N, fun _ => g, fun _ => l, fun x hx => by rw [Fintype.sum_unique]; exact b x hx⟩

omit [DecidableEq K] in
theorem Weak.less {Y Z : (I ⊕ K → ℝ) → ℝ} (h : Weak A Z) (b : ∀ x, (∀ k, |x (Sum.inr k)| ≤ 1) → |Y x| ≤ Z x) : Weak A Y := by
  obtain ⟨B, i, C, q, N, g, l, b'⟩ := h
  exact ⟨B, i, C, q, N, g, l, fun x hx => (b x hx).trans ((le_abs_self _).trans (b' x hx))⟩

variable {r : ℝ} {d : I → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem slow_pow {F : ℝ → (I ⊕ K → ℝ) → ℂ} (h : Slow r d F) (n : ℕ) : Slow r d fun t y => F t y ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact Slow.const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem slow_prod {B : Type*} (s : Finset B) {F : B → ℝ → (I ⊕ K → ℝ) → ℂ} (h : ∀ b, Slow r d (F b)) : Slow r d fun t y => ∏ b ∈ s, F b t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Slow.const 1
  | insert b s hb ih => simp only [Finset.prod_insert hb]; exact (h b).mul ih

omit [DecidableEq K] in
/-- **Weak energies die out faster than every power of the time.** -/
theorem Weak.fast (home : ∀ k, a k ∈ A) {Y : (I ⊕ K → ℝ) → ℝ} (h : Weak A Y) {v : ℝ} (v0 : 0 < v) (r : ℝ) : Fast r (v • up A) fun _ (y : I ⊕ K → ℝ) => (Y ((turn a).symm y) : ℂ) := by
  obtain ⟨B, _, C, q, N, g, l, b⟩ := h
  let E : B → (I → ℝ) → ℝ := fun b x => Real.exp (-(3 / 2) * ∑ k, (N b k : ℝ) * x (a k))
  have hE : ∀ b, Grows (E b) (up A) (-(3 / 2) * ∑ k, (N b k : ℝ)) := fun b => by
    refine Scales.grows (fun y s => ?_) (by fun_prop)
    show Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    have : ∀ k, (y + s • up A) (a k) = y (a k) + s := fun k => by rw [Pi.add_apply, Pi.smul_apply, up, if_pos (home k), smul_eq_mul, mul_one]
    simp only [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  let G : ℝ → (I ⊕ K → ℝ) → ℂ := fun _ y => ∑ b, ((C b (low y) * E b (low y) : ℝ) : ℂ) * ∏ k, ((|y (Sum.inr k)| : ℝ) : ℂ) ^ N b k
  have hG : Fast r (v • up A) G := Fast.sum _ fun b => (((g b).mul (hE b)).fast (by linarith [l b]) v0 r).mul_slow (slow_prod _ fun k => slow_pow ⟨1, 1, zero_le_one, Eventually.of_forall fun t y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_abs, one_mul, pow_one]
    show |y (Sum.inr k) + t * 0| ≤ t
    rw [mul_zero, add_zero]; exact hy.2 k⟩ _)
  -- The fields get small.
  obtain ⟨c, c0, hc⟩ := beats (c := 3 / 2 * v) (by linarith) 2
  have small : ∀ᶠ t in atTop, ∀ y : I ⊕ K → ℝ, Near r t y → ∀ k, |(turn a).symm (y + t • lift (v • up A)) (Sum.inr k)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max 1 (Real.exp (3 / 2 * |r|) * c))] with t ht y hy k
    have t1 : 1 ≤ t := (le_max_left _ _).trans ht
    have t0 : 0 < t := by linarith
    have tc := (le_max_right _ _).trans ht
    show |Real.exp (-(3 / 2 * (y (Sum.inl (a k)) + t * (v * up A (a k))))) * (y (Sum.inr k) + t * 0)| ≤ 1
    rw [up, if_pos (home k), mul_zero, add_zero, mul_one, abs_mul, Real.abs_exp, show -(3 / 2 * (y (Sum.inl (a k)) + t * v)) = -(3 / 2) * y (Sum.inl (a k)) + -(3 / 2 * v * t) by ring, Real.exp_add]
    have q₁ : Real.exp (-(3 / 2) * y (Sum.inl (a k))) ≤ Real.exp (3 / 2 * |r|) := Real.exp_le_exp.mpr (by
      have := (hy.1 (a k)).trans (le_abs_self r)
      have := neg_abs_le (y (Sum.inl (a k)))
      linarith)
    calc _ ≤ Real.exp (3 / 2 * |r|) * (c / t ^ 2) * t := mul_le_mul (mul_le_mul q₁ (hc t t0) (Real.exp_pos _).le (Real.exp_pos _).le) (hy.2 k) (abs_nonneg _) (by positivity)
      _ = Real.exp (3 / 2 * |r|) * c / t := by field_simp
      _ ≤ 1 := (div_le_one t0).mpr tc
  intro n
  obtain ⟨c', c0', b'⟩ := hG n
  refine ⟨c', c0', ?_⟩
  filter_upwards [b', small] with t b' sm y hy
  refine le_trans ?_ (b' y hy)
  rw [Complex.norm_real, Real.norm_eq_abs]
  generalize hz : y + t • lift (v • up A) = z at *
  refine (b _ (hz ▸ sm y hy)).trans ?_
  have e : ∑ b, C b (low ((turn a).symm z)) * ∏ k, |(turn a).symm z (Sum.inr k)| ^ N b k = ∑ b, C b (low z) * E b (low z) * ∏ k, |z (Sum.inr k)| ^ N b k := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show low ((turn a).symm z) = low z from rfl, mul_assoc]
    congr 1
    show ∏ k, |Real.exp (-(3 / 2 * z (Sum.inl (a k)))) * z (Sum.inr k)| ^ N b k = Real.exp (-(3 / 2) * ∑ k, (N b k : ℝ) * low z (a k)) * _
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [abs_mul, Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
    congr 2
    show _ = -(3 / 2) * ((N b k : ℝ) * z (Sum.inl (a k))); ring
  rw [e]
  refine (le_abs_self _).trans (le_of_eq ?_)
  show _ = ‖∑ b, ((C b (low z) * E b (low z) : ℝ) : ℂ) * ∏ k, ((|z (Sum.inr k)| : ℝ) : ℂ) ^ N b k‖
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast; rfl

variable {L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

/-- All energies together. The field `k` has the mass `m k`, and its energy goes with the volume of its place. `Y` are all other energies in which the fields take part. -/
noncomputable def full (A : Finset I) (a : K → I) (Λ : ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) (m : K → ℝ) (Y : (I ⊕ K → ℝ) → ℝ) (x : I ⊕ K → ℝ) : ℝ := Hubble.energy A Λ G₁ G₀ D (low x) + ∑ k, Real.exp (3 * x (Sum.inl (a k))) * (m k ^ 2 * x (Sum.inr k) ^ 2 / 2) + Y x

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : State (volume : Measure (I ⊕ K → ℝ)) →ₗᵢ[ℂ] J}

/-- **Time in a universe with a positive cosmological constant and heavy fields**, in the time of clocks that are carried along with it. The fields may act on each other and on all else, as long as this dies out when the universe grows.
    There is an energy operator. Whichever one takes, there are states that never change, and in each of them, near any finite number of questions, there are ones that each tell time and law for ever, and they all tell one time. -/
theorem emerges (dense : DenseRange j) (c : Universe A L p Λ P G₁ G₀ D) {n : ℝ} (n0 : n < 0) (thin : Grows D (up A) n) (a : K → I) (home : ∀ k, a k ∈ A) {m : K → ℝ} (heavy : ∀ k, 9 * p * Λ < m k ^ 2) {Y : (I ⊕ K → ℝ) → ℝ} (cY : Continuous Y) (weak : Weak A Y) :
    Emerges j (flux (all a P) (full A a Λ G₁ G₀ D m Y)) := by
  obtain ⟨a₀, h₀⟩ := c.some
  obtain ⟨s, ds⟩ : ∃ s, s = √(Λ / (9 * p)) := ⟨_, rfl⟩
  have s0 : 0 < Λ / (9 * p) := div_pos c.lam (by linarith [c.pos])
  have hs : Λ = 9 * p * s ^ 2 := by rw [ds, Real.sq_sqrt s0.le]; field_simp [c.pos.ne']
  obtain ⟨v, hv⟩ : ∃ v, v = 6 * p * s := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv, ds]; exact mul_pos (by linarith [c.pos]) (Real.sqrt_pos.mpr s0)
  have hm : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2 := fun k => by
    have : (3 / 2 * v) ^ 2 = 9 * p * Λ := by rw [hs, hv]; ring
    rw [this]; exact heavy k
  have cE : Continuous (Hubble.energy A Λ G₁ G₀ D) := (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add c.curve.continuous).add c.rest.continuous).add c.cont
  have sails : Sails a P (whole A Λ G₁ G₀ D m fun y => Y ((turn a).symm y)) (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) (v • up A) (tone m v) :=
    { even := c.even
      factor := c.factor
      cont := ((cE.comp low_cont).add (continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_const.mul ((continuous_apply _).pow 2)))).add (cY.comp (turn a).symm.continuous)
      phase := (c.more (hum m v)).wave_smooth _ _
      moves := fun e => by
        have := congrFun e a₀
        rw [Pi.smul_apply, up, if_pos h₀, smul_eq_mul, mul_one] at this
        exact v0.ne' this
      pos := tone_pos hm
      fast := fun g sg cg r => waste_fast a c h₀ home hm v0 hv hs (weak.fast home v0 r) n0 thin sg cg }
  refine Massive.sails dense sails fun x => ?_
  unfold full Residue.whole
  show _ = _ + _ + Y ((turn a).symm (swell a x))
  rw [show (turn a).symm (swell a x) = x from (turn a).symm_apply_apply x, show low (swell a x) = low x from rfl, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = 1 / 2 * (m k ^ 2 * (Real.exp (3 / 2 * x (Sum.inl (a k))) * x (Sum.inr k)) ^ 2)
  rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 / 2 * x (Sum.inl (a k))) = 3 * x (Sum.inl (a k)) by push_cast; ring]; ring

#print axioms Weak.fast
#print axioms emerges
end Laden
