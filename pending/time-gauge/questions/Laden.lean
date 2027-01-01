import Massive

/- Time in a universe with a positive cosmological constant and heavy fields that act on each other. Which interactions are weak enough? All that thin out faster than the volume grows. -/
namespace Laden
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Tame Mass Heavy Residue Extent Massive
open scoped Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {a : K → I → ℝ} {A : Finset I}

/-- **A weak energy.** It is at most a sum of terms. Each is a function of the sizes and the other quantities that grows as the power `q` of the size, times powers `N` of the fields. When the universe grows, the field `k` shrinks as the power `gain a k (up A)` of the size, and there have to be enough fields in every term for it to die out.
    This has to hold only as long as the fields are small, where one may measure them in any finite number of ways `e` in which they shrink. -/
def Weak (a : K → I → ℝ) (A : Finset I) (Y : (I ⊕ K → ℝ) → ℝ) : Prop := ∃ (E : Type) (_ : Fintype E) (e : E → K → I → ℝ) (B : Type) (_ : Fintype B) (C : B → (I → ℝ) → ℝ) (q : B → ℝ) (N : B → K → ℕ),
  (∀ s k, gain (e s) k (up A) < gain a k (up A)) ∧ (∀ b, Grows (C b) (up A) (q b)) ∧ (∀ b, q b < ∑ k, (N b k : ℝ) * gain a k (up A)) ∧
  ∀ x, (∀ s k, Real.exp (gain (e s) k (low x)) * |x (Sum.inr k)| ≤ 1) → |Y x| ≤ ∑ b, C b (low x) * ∏ k, |x (Sum.inr k)| ^ N b k

omit [DecidableEq K] in
theorem Weak.add {Y Z : (I ⊕ K → ℝ) → ℝ} (h : Weak a A Y) (h' : Weak a A Z) : Weak a A fun x => Y x + Z x := by
  obtain ⟨E, _, e, B, _, C, q, N, u, g, l, b⟩ := h
  obtain ⟨E', _, e', B', _, C', q', N', u', g', l', b'⟩ := h'
  refine ⟨E ⊕ E', inferInstance, Sum.elim e e', B ⊕ B', inferInstance, Sum.elim C C', Sum.elim q q', Sum.elim N N', fun s => by rcases s with s | s; exacts [u s, u' s], fun b => by rcases b with b | b; exacts [g b, g' b], fun b => by rcases b with b | b; exacts [l b, l' b], fun x hx => ?_⟩
  rw [Fintype.sum_sum_type]
  exact (abs_add_le _ _).trans (add_le_add (b x fun s => hx (Sum.inl s)) (b' x fun s => hx (Sum.inr s)))

omit [DecidableEq K] in
theorem Weak.zero : Weak a A fun _ : I ⊕ K → ℝ => 0 := ⟨Empty, inferInstance, Empty.elim, Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun b => b.elim, fun b => b.elim, fun b => b.elim, fun x _ => by simp⟩

omit [DecidableEq K] in
theorem Weak.sum {B : Type*} (s : Finset B) {Y : B → (I ⊕ K → ℝ) → ℝ} (h : ∀ b, Weak a A (Y b)) : Weak a A fun x => ∑ b ∈ s, Y b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Weak.zero
  | insert b s hb ih => simp only [Finset.sum_insert hb]; exact (h b).add ih

omit [DecidableEq K] in
/-- One term. -/
theorem Weak.of {Y : (I ⊕ K → ℝ) → ℝ} {C : (I → ℝ) → ℝ} {q : ℝ} (g : Grows C (up A) q) (N : K → ℕ) (l : q < ∑ k, (N k : ℝ) * gain a k (up A)) (b : ∀ x, |Y x| ≤ C (low x) * ∏ k, |x (Sum.inr k)| ^ N k) : Weak a A Y :=
  ⟨Empty, inferInstance, Empty.elim, Unit, inferInstance, fun _ => C, fun _ => q, fun _ => N, fun s => s.elim, fun _ => g, fun _ => l, fun x _ => by rw [Fintype.sum_unique]; exact b x⟩

omit [DecidableEq K] in
/-- What is smaller than a weak energy, as long as the fields are small, is weak. -/
theorem Weak.less {Y Z : (I ⊕ K → ℝ) → ℝ} (h : Weak a A Z) {f : K → I → ℝ} (u' : ∀ k, gain f k (up A) < gain a k (up A)) (b : ∀ x, (∀ k, Real.exp (gain f k (low x)) * |x (Sum.inr k)| ≤ 1) → |Y x| ≤ Z x) : Weak a A Y := by
  obtain ⟨E, _, e, B, i, C, q, N, u, g, l, b'⟩ := h
  exact ⟨E ⊕ Unit, inferInstance, Sum.elim e fun _ => f, B, i, C, q, N, fun s => by rcases s with s | s; exacts [u s, u'], g, l, fun x hx => (b x (hx (Sum.inr ()))).trans ((le_abs_self _).trans (b' x fun s => hx (Sum.inl s)))⟩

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

omit [Fintype K] [DecidableEq K] in
/-- **The fields get small**, however one measures them, as long as they shrink. -/
theorem small {e : K → I → ℝ} {k : K} (u : gain e k (up A) < gain a k (up A)) {v : ℝ} (v0 : 0 < v) (r : ℝ) :
    ∀ᶠ t in atTop, ∀ y : I ⊕ K → ℝ, Near r t y → Real.exp (gain e k (low ((turn a).symm (y + t • lift (v • up A))))) * |(turn a).symm (y + t • lift (v • up A)) (Sum.inr k)| ≤ 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = gain a k (up A) - gain e k (up A) := ⟨_, rfl⟩
  obtain ⟨c, c0, hc⟩ := beats (c := v * δ) (mul_pos v0 (by linarith)) 2
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, |e k i - a k i| * |r| := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp M * c))] with t ht y hy
  have t1 : 1 ≤ t := (le_max_left _ _).trans ht
  have t0 : 0 < t := by linarith
  have tc := (le_max_right _ _).trans ht
  have low' : low ((turn a).symm (y + t • lift (v • up A))) = low y + (t * v) • up A := by rw [mul_smul]; rfl
  have high' : (turn a).symm (y + t • lift (v • up A)) (Sum.inr k) = Real.exp (-gain a k (low y + (t * v) • up A)) * y (Sum.inr k) := by
    show Real.exp (-gain a k (low (y + t • lift (v • up A)))) * (y (Sum.inr k) + t * 0) = _
    rw [mul_zero, add_zero, low_add, mul_smul]
  have near : gain e k (low y) - gain a k (low y) ≤ M := by
    unfold gain; rw [← Finset.sum_sub_distrib, hM]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hy.1 i).trans (le_abs_self r)) (abs_nonneg _)
  rw [low', high', abs_mul, Real.abs_exp, ← mul_assoc, ← Real.exp_add, gain_add, gain_smul, gain_add, gain_smul]
  have p : Real.exp (gain e k (low y) + t * v * gain e k (up A) + -(gain a k (low y) + t * v * gain a k (up A))) ≤ Real.exp M * (c / t ^ 2) := by
    rw [show gain e k (low y) + t * v * gain e k (up A) + -(gain a k (low y) + t * v * gain a k (up A)) = (gain e k (low y) - gain a k (low y)) + -(v * δ * t) by rw [hδ]; ring, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr near) (hc t t0) (Real.exp_pos _).le (Real.exp_pos _).le
  calc _ ≤ Real.exp M * (c / t ^ 2) * t := mul_le_mul p (hy.2 k) (abs_nonneg _) (by positivity)
    _ = Real.exp M * c / t := by field_simp
    _ ≤ 1 := (div_le_one t0).mpr tc

omit [DecidableEq K] in
/-- **Weak energies die out faster than every power of the time.** -/
theorem Weak.fast {Y : (I ⊕ K → ℝ) → ℝ} (h : Weak a A Y) {v : ℝ} (v0 : 0 < v) (r : ℝ) : Fast r (v • up A) fun _ (y : I ⊕ K → ℝ) => (Y ((turn a).symm y) : ℂ) := by
  obtain ⟨E, _, e, B, _, C, q, N, u, g, l, b⟩ := h
  let F : B → (I → ℝ) → ℝ := fun b x => Real.exp (-∑ k, (N b k : ℝ) * gain a k x)
  have hF : ∀ b, Grows (F b) (up A) (-∑ k, (N b k : ℝ) * gain a k (up A)) := fun b => by
    refine Scales.grows (fun y s => ?_) (Real.continuous_exp.comp (continuous_finset_sum _ fun k _ => continuous_const.mul (gain_smooth (m := 0) a k).continuous).neg)
    show Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    rw [neg_mul, ← neg_add, neg_inj, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [gain_add, gain_smul]; ring
  let G : ℝ → (I ⊕ K → ℝ) → ℂ := fun _ y => ∑ b, ((C b (low y) * F b (low y) : ℝ) : ℂ) * ∏ k, ((|y (Sum.inr k)| : ℝ) : ℂ) ^ N b k
  have hG : Fast r (v • up A) G := Fast.sum _ fun b => (((g b).mul (hF b)).fast (by linarith [l b]) v0 r).mul_slow (slow_prod _ fun k => slow_pow ⟨1, 1, zero_le_one, Eventually.of_forall fun t y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_abs, one_mul, pow_one]
    show |y (Sum.inr k) + t * 0| ≤ t
    rw [mul_zero, add_zero]; exact hy.2 k⟩ _)
  have sm : ∀ᶠ t in atTop, ∀ s k, ∀ y : I ⊕ K → ℝ, Near r t y → Real.exp (gain (e s) k (low ((turn a).symm (y + t • lift (v • up A))))) * |(turn a).symm (y + t • lift (v • up A)) (Sum.inr k)| ≤ 1 :=
    eventually_all.mpr fun s => eventually_all.mpr fun k => small (u s k) v0 r
  intro n
  obtain ⟨c', c0', b'⟩ := hG n
  refine ⟨c', c0', ?_⟩
  filter_upwards [b', sm] with t b' sm y hy
  refine le_trans ?_ (b' y hy)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have sm' := fun s k => sm s k y hy
  generalize y + t • lift (v • up A) = z at *
  refine (b _ sm').trans ?_
  have e : ∑ b, C b (low ((turn a).symm z)) * ∏ k, |(turn a).symm z (Sum.inr k)| ^ N b k = ∑ b, C b (low z) * F b (low z) * ∏ k, |z (Sum.inr k)| ^ N b k := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show low ((turn a).symm z) = low z from rfl, mul_assoc]
    congr 1
    show ∏ k, |Real.exp (-gain a k (low z)) * z (Sum.inr k)| ^ N b k = Real.exp (-∑ k, (N b k : ℝ) * gain a k (low z)) * _
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [abs_mul, Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [e]
  refine (le_abs_self _).trans (le_of_eq ?_)
  show _ = ‖∑ b, ((C b (low z) * F b (low z) : ℝ) : ℂ) * ∏ k, ((|z (Sum.inr k)| : ℝ) : ℂ) ^ N b k‖
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast; rfl

variable {L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

/-- All energies together. The field `k` has the mass `m k`, and its energy goes with the square of its own factor. For a field without a direction this is the volume of its place. `Y` are all other energies in which the fields take part. -/
noncomputable def full (A : Finset I) (a : K → I → ℝ) (Λ : ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) (m : K → ℝ) (Y : (I ⊕ K → ℝ) → ℝ) (x : I ⊕ K → ℝ) : ℝ := Hubble.energy A Λ G₁ G₀ D (low x) + ∑ k, Real.exp (2 * gain a k (low x)) * (m k ^ 2 * x (Sum.inr k) ^ 2 / 2) + Y x

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : State (volume : Measure (I ⊕ K → ℝ)) →ₗᵢ[ℂ] J}

omit [DecidableEq I] [DecidableEq K] in
theorem full_eq (Λ : ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) (m : K → ℝ) (Y : (I ⊕ K → ℝ) → ℝ) (x : I ⊕ K → ℝ) : full A a Λ G₁ G₀ D m Y x = whole A Λ G₁ G₀ D m (fun y => Y ((turn a).symm y)) (swell a x) := by
  unfold full Residue.whole
  show _ = _ + _ + Y ((turn a).symm (swell a x))
  rw [show (turn a).symm (swell a x) = x from (turn a).symm_apply_apply x, show low (swell a x) = low x from rfl, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = 1 / 2 * (m k ^ 2 * (Real.exp (gain a k (low x)) * x (Sum.inr k)) ^ 2)
  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring

omit [DecidableEq I] [DecidableEq K] in
theorem full_cont {Λ : ℝ} {m : K → ℝ} (c₁ : Continuous G₁) (c₀ : Continuous G₀) (cD : Continuous D) {Y : (I ⊕ K → ℝ) → ℝ} (cY : Continuous Y) : Continuous (full A a Λ G₁ G₀ D m Y) := by
  have cE : Continuous (Hubble.energy A Λ G₁ G₀ D) := (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add c₁).add c₀).add cD
  exact ((cE.comp low_cont).add (continuous_finset_sum _ fun k _ => (Real.continuous_exp.comp (continuous_const.mul (gain_low a k))).mul ((continuous_const.mul ((continuous_apply _).pow 2)).div_const _))).add cY

/-- **A state is carried along** with the sizes. -/
theorem carried (c : Universe A L p Λ P G₁ G₀ D) {n : ℝ} (n0 : n < 0) (thin : Grows D (up A) n) (a : K → I → ℝ) {m : K → ℝ} (heavy : ∀ k, 4 * p * Λ * gain a k (up A) ^ 2 < m k ^ 2) {Y : (I ⊕ K → ℝ) → ℝ} (cY : Continuous Y) (weak : Weak a A Y) :
    ∃ v : ℝ, 0 < v ∧ ∃ (S : (I → ℝ) → ℝ) (ζ : K → ℂ), Sails a P (whole A Λ G₁ G₀ D m fun y => Y ((turn a).symm y)) S (v • up A) ζ := by
  obtain ⟨a₀, h₀⟩ := c.some
  obtain ⟨s, ds⟩ : ∃ s, s = √(Λ / (9 * p)) := ⟨_, rfl⟩
  have s0 : 0 < Λ / (9 * p) := div_pos c.lam (by linarith [c.pos])
  have hs : Λ = 9 * p * s ^ 2 := by rw [ds, Real.sq_sqrt s0.le]; field_simp [c.pos.ne']
  obtain ⟨v, hv⟩ : ∃ v, v = 6 * p * s := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv, ds]; exact mul_pos (by linarith [c.pos]) (Real.sqrt_pos.mpr s0)
  obtain ⟨b, hb⟩ : ∃ b : K → ℝ, ∀ k, b k = gain a k (v • up A) := ⟨_, fun _ => rfl⟩
  have hm : ∀ k, b k ^ 2 < m k ^ 2 := fun k => by
    have : b k ^ 2 = 4 * p * Λ * gain a k (up A) ^ 2 := by rw [hb, gain_smul, hs, hv]; ring
    rw [this]; exact heavy k
  have cE : Continuous (Hubble.energy A Λ G₁ G₀ D) := (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add c.curve.continuous).add c.rest.continuous).add c.cont
  exact ⟨v, v0, Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v, tone m b,
    { even := c.even
      factor := c.factor
      cont := ((cE.comp low_cont).add (continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_const.mul ((continuous_apply _).pow 2)))).add (cY.comp (turn a).symm.continuous)
      phase := (c.more (hum m b)).wave_smooth _ _
      moves := fun e => by
        have := congrFun e a₀
        rw [Pi.smul_apply, up, if_pos h₀, smul_eq_mul, mul_one] at this
        exact v0.ne' this
      pos := tone_pos hm
      fast := fun g sg cg r => waste_fast a c h₀ hb hm v0 hv hs (weak.fast v0 r) n0 thin sg cg }⟩

/-- **Time in a universe with a positive cosmological constant and heavy fields**, in the time of clocks that are carried along with it. The fields may act on each other and on all else, as long as this dies out when the universe grows. Every field may shrink with its own power of the size, and the faster it does, the heavier it has to be.
    There is an energy operator. Whichever one takes, there are states that never change, and in each of them, almost all questions tell time and law for ever, and they all tell one time. -/
theorem emerges (dense : DenseRange j) (c : Universe A L p Λ P G₁ G₀ D) {n : ℝ} (n0 : n < 0) (thin : Grows D (up A) n) (a : K → I → ℝ) {m : K → ℝ} (heavy : ∀ k, 4 * p * Λ * gain a k (up A) ^ 2 < m k ^ 2) {Y : (I ⊕ K → ℝ) → ℝ} (cY : Continuous Y) (weak : Weak a A Y) :
    Emerges j (flux (all a P) (full A a Λ G₁ G₀ D m Y)) := by
  obtain ⟨v, _, S, ζ, sails⟩ := carried c n0 thin a heavy cY weak
  exact Massive.sails dense sails (full_eq Λ G₁ G₀ D m Y)

#print axioms Weak.fast
#print axioms emerges
end Laden
