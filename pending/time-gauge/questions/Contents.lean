import Laden
import Observed

/- A universe with a positive cosmological constant, curved space, matter, radiation, and heavy quantum fields that act on each other. There are fields without a direction, as the Higgs field, and fields with a direction, as the ones of the W and Z particles. All is written out. -/
namespace Contents
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Observed Laden
open scoped Topology

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- The logarithm of the length in each of the three directions at a place: the one of the size, plus a sum of the two distortions. -/
noncomputable def ruler : Fin 3 → Fin 5 → ℝ := ![![1, 1, √3, 0, 0], ![1, 1, -√3, 0, 0], ![1, -2, 0, 0, 0]]

/-- What one measures of a field. For a field without a direction (`none`) it is the field. For the part of a field in the direction `i` it is this part over the length in this direction. -/
noncomputable def mark : Option (Fin 3) → Fin 5 → ℝ
  | none => 0
  | some i => -ruler i

/-- The same for the field `k` at the place `a k`. -/
noncomputable def look (a : K → X) (b : K → Option (Fin 3)) (k : K) (i : X × Fin 5) : ℝ := if i.1 = a k then mark (b k) i.2 else 0

/-- The factor of the field `k`: what one measures of it, times the square root of the volume. -/
noncomputable def part (a : K → X) (b : K → Option (Fin 3)) (k : K) (i : X × Fin 5) : ℝ := if i.1 = a k then mark (b k) i.2 + (if i.2 = 0 then 3 / 2 else 0) else 0

variable (a : K → X) (b : K → Option (Fin 3))

omit [Fintype K] [DecidableEq K] in
theorem look_gain (k : K) (y : X × Fin 5 → ℝ) : gain (look a b) k y = ∑ i, mark (b k) i * y (a k, i) := by
  unfold gain look
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (a k) (fun x _ n => Finset.sum_eq_zero fun i _ => by rw [if_neg n, zero_mul]) (fun n => absurd (Finset.mem_univ _) n)]
  exact Finset.sum_congr rfl fun i _ => by rw [if_pos rfl]

omit [Fintype K] [DecidableEq K] in
theorem part_gain (k : K) (y : X × Fin 5 → ℝ) : gain (part a b) k y = gain (look a b) k y + 3 / 2 * y (a k, 0) := by
  rw [look_gain]
  unfold gain part
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (a k) (fun x _ n => Finset.sum_eq_zero fun i _ => by rw [if_neg n, zero_mul]) (fun n => absurd (Finset.mem_univ _) n)]
  simp only [if_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]

omit [Fintype K] [DecidableEq K] in
theorem look_up (k : K) : gain (look a b) k (up (sizes X)) = mark (b k) 0 := by
  have : ∀ i : Fin 5, up (sizes X) (a k, i) = if i = 0 then 1 else 0 := fun i => by simp [up, sizes]
  rw [look_gain]; simp [this]

omit [Fintype K] [DecidableEq K] in
theorem part_up (k : K) : gain (part a b) k (up (sizes X)) = mark (b k) 0 + 3 / 2 := by
  rw [part_gain, look_up]; simp [up, sizes]

/-- All that is not a heavy field, as one sees it from the place `x`: the ratios of the sizes, and the other quantities. -/
def view (x : X) (y : X × Fin 5 → ℝ) (i : X × Fin 5) : ℝ := if i.2 = 0 then y i - y (x, 0) else y i

/-- The heavy field `k` lives at the place `a k`. What the fields do besides having a mass has the density `U x` at the place `x`. This is any function of one over the size of the place, of all else that one sees from there, and of what one measures of the fields. -/
noncomputable def acts (U : X → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℝ) (y : (X × Fin 5) ⊕ K → ℝ) : ℝ :=
  ∑ x, Real.exp (3 * y (Sum.inl (x, 0))) * U x (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y)) fun k => Real.exp (gain (look a b) k (low y)) * y (Sum.inr k)

/-- One field, `n` times. -/
theorem alone (y : K → ℝ) (k : K) (n : ℕ) : ∏ l, |y l| ^ (if l = k then n else 0) = |y k| ^ n := by
  rw [Finset.prod_eq_single k (fun l _ h => by rw [if_neg h, pow_zero]) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

theorem count (k : K) (n : ℕ) (z : K → ℝ) : ∑ l, (((if l = k then n else 0 : ℕ)) : ℝ) * z l = n * z k := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [if_neg h, Nat.cast_zero, zero_mul]) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

omit [Fintype X] in
omit [DecidableEq X] in
theorem view_cont (x : X) : Continuous (view x) := continuous_pi fun i => by
  unfold view; split_ifs
  · exact (continuous_apply _).sub (continuous_apply _)
  · exact continuous_apply _

theorem view_up (x : X) (y : X × Fin 5 → ℝ) (s : ℝ) : view x (y + s • up (sizes X)) = view x y := funext fun i => by
  obtain ⟨z, i⟩ := i
  unfold view
  by_cases h : i = 0
  · subst h; simp only [up_size, if_true]; ring
  · simp only [if_neg h, up_else y s z h]

/-- What one sees from a place settles down when the universe grows. -/
theorem settles {c : ℝ → (X × Fin 5 → ℝ) → ℝ} (cc : Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c q.1 q.2) (x : X) : Grows (fun y => |c (Real.exp (-y (x, 0))) (view x y)|) (up (sizes X)) 0 := fun r => by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.exp |r|)).prod ((isCompact_closedBall (0 : X × Fin 5 → ℝ) r).image (view_cont x)) |>.exists_bound_of_continuousOn cc.continuousOn
  refine ⟨0, |M|, abs_nonneg _, fun s s0 y hy => ?_⟩
  rw [abs_abs, view_up, up_size, zero_mul, Real.exp_zero, mul_one]
  refine (hM (_, _) ⟨⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩, ⟨y, by rwa [mem_closedBall, dist_zero_right], rfl⟩⟩).trans (le_abs_self _)
  have := (norm_le_pi_norm y (x, 0)).trans (hy.trans (le_abs_self r))
  have := neg_abs_le (y (x, 0))
  rw [Real.norm_eq_abs] at *
  linarith

/-- **Counting powers.** `n` times a field and `s` times one over the size is weak, when all of it thins out faster than the volume grows. A field counts for the square root of the volume, whether it has a direction or not. -/
theorem counts {c : ℝ → (X × Fin 5 → ℝ) → ℝ} (cc : Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c q.1 q.2) (x : X) (k : K) {n s : ℕ} (h : (3 : ℝ) < s + 3 / 2 * n) :
    Weak (part a b) (sizes X) fun y : (X × Fin 5) ⊕ K → ℝ => Real.exp (3 * y (Sum.inl (x, 0))) * |c (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y))| * (Real.exp (-y (Sum.inl (x, 0))) ^ s * (Real.exp (gain (look a b) k (low y)) * |y (Sum.inr k)|) ^ n) := by
  have g₁ : Grows (fun y : X × Fin 5 → ℝ => Real.exp (3 * y (x, 0))) (up (sizes X)) 3 := Scales.grows (fun y t => by
    simp only [up_size]; rw [mul_add, Real.exp_add, mul_comm]) (by fun_prop)
  have g₂ : Grows (fun y : X × Fin 5 → ℝ => Real.exp (-y (x, 0)) ^ s) (up (sizes X)) (-s) := Scales.grows (fun y t => by
    simp only [up_size]
    rw [neg_add, Real.exp_add, mul_pow, mul_comm, ← Real.exp_nat_mul (-t)]; congr 2; ring) (by fun_prop)
  have g₃ : Grows (fun y : X × Fin 5 → ℝ => Real.exp (gain (look a b) k y) ^ n) (up (sizes X)) (n * mark (b k) 0) := Scales.grows (fun y t => by
    simp only [gain_add, gain_smul, look_up]
    rw [Real.exp_add, mul_pow, mul_comm, ← Real.exp_nat_mul (t * _)]; congr 2; ring) ((Real.continuous_exp.comp (gain_smooth (m := 0) _ k).continuous).pow n)
  refine Weak.of ((g₁.mul (settles cc x)).mul (g₂.mul g₃)) (fun l => if l = k then n else 0) ?_ fun y => ?_
  · rw [count, part_up]; nlinarith
  · rw [alone, abs_of_nonneg (by positivity), mul_pow]
    refine le_of_eq ?_
    show _ = Real.exp (3 * y (Sum.inl (x, 0))) * |c (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y))| * (Real.exp (-y (Sum.inl (x, 0))) ^ s * Real.exp (gain (look a b) k (low y)) ^ n) * _
    ring

variable {U : X → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℝ} {c : X → ℝ → (X × Fin 5 → ℝ) → ℝ}

/-- **All densities that thin out fast enough are weak**: of the third order in the fields, or of the second with one over the size, or of the first with one over the square of the size. -/
theorem weak (cc : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c x q.1 q.2) (thin : ∀ x ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → |U x ε o φ| ≤ c x ε o * ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|)) :
    Weak (part a b) (sizes X) (acts a b U) := by
  refine Weak.sum _ fun x => ?_
  refine (Weak.sum Finset.univ fun k => ((counts a b (cc x) x k (n := 3) (s := 0) (by norm_num)).add (counts a b (cc x) x k (n := 2) (s := 1) (by norm_num))).add (counts a b (cc x) x k (n := 1) (s := 2) (by norm_num))).less (f := look a b) (fun k => by rw [look_up, part_up]; linarith) fun y hy => ?_
  rw [abs_mul, Real.abs_exp]
  have q := thin x (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y)) (fun k => Real.exp (gain (look a b) k (low y)) * y (Sum.inr k)) (Real.exp_pos _) fun k => by
    rw [abs_mul, Real.abs_exp]; exact hy k
  refine (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun k _ => by positivity))) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul, Real.abs_exp]; ring

omit [DecidableEq K] in
omit [Fintype K] in
theorem acts_cont (cU : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => U x q.1 q.2.1 q.2.2) : Continuous (acts a b U) :=
  continuous_finset_sum _ fun x _ => (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).mul ((cU x).comp (((Real.continuous_exp.comp (continuous_apply _).neg)).prodMk
    (((view_cont x).comp (continuous_pi fun _ => continuous_apply _)).prodMk (continuous_pi fun k => (Real.continuous_exp.comp (gain_low _ k)).mul (continuous_apply _)))))

theorem light_thins {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x)) : Grows (light R) (up (sizes X)) (-1) := by
  refine Scales.grows (fun y s => ?_) (continuous_finset_sum _ fun x _ => (Real.continuous_exp.comp (continuous_apply _).neg).mul ((cR x).comp (continuous_apply _)))
  unfold light
  simp only [up_size, up_else y s _ (show (4 : Fin 5) ≠ 0 by decide)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [neg_add, Real.exp_add, neg_one_mul]; ring

theorem mark_none : mark none 0 = 0 := rfl

theorem mark_some (i : Fin 3) : mark (some i) 0 = -1 := by
  show -ruler i 0 = -1
  fin_cases i <;> rfl

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : State (volume : Measure ((X × Fin 5) ⊕ K → ℝ)) →ₗᵢ[ℂ] J}

/-- **Time in a universe with everything that is observed, and heavy fields that act on each other**, in the time of clocks that are carried along.
    `Λ` is positive. The space at every place may be curved in any way. There is matter at rest, radiation, and a massless field. There are any finite number of heavy fields, with the masses `m k`, with and without a direction. A field without a direction has to be heavier than `√(3 / 4 Λ)`, which is `3 / 2` times the rate at which the sizes grow. A field with a direction has to be heavier than `√(1 / 12 Λ)`, which is half of this rate.
    The fields act on each other, on the massless field, and on the shape of space at all places, with any energy density `U` that thins out faster than the volume grows. -/
theorem emerges [Nonempty X] (dense : DenseRange j) {Λ : ℝ} (lam : 0 < Λ) {V : X → (Fin 2 → ℝ) → ℝ} (sV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (sM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x))
    {m : K → ℝ} (heavy : ∀ k, (if b k = none then 3 / 4 else 1 / 12) * Λ < m k ^ 2) (cU : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => U x q.1 q.2.1 q.2.2) (cc : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c x q.1 q.2)
    (thin : ∀ x ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → |U x ε o φ| ≤ c x ε o * ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|)) :
    Emerges j (flux (all (part a b) factor) (full (sizes X) (part a b) Λ (bent V w) (dust M) (light R) m (acts a b U))) := by
  refine Laden.emerges dense (Observed.whole lam sV w sM cR) (by norm_num : (-1 : ℝ) < 0) (light_thins cR) _ (fun k => ?_) (acts_cont a b cU) (weak a b cc thin)
  refine lt_of_eq_of_lt ?_ (heavy k)
  rw [part_up]
  rcases b k with _ | i
  · rw [mark_none, if_pos rfl]; ring
  · rw [mark_some, if_neg (by simp)]; ring

omit [DecidableEq K] in
/-- **Which densities thin out fast enough?** All products of fields and powers of one over the size, when there is at least one field, and three times the number of fields plus twice the power is more than six. So three or more fields always do, such as the fourth power of the Higgs field and all in which the W and Z particles act on each other or on the Higgs field. Two fields do with one slope. One field does with two. -/
theorem products {N : K → ℕ} {s : ℕ} (one : 1 ≤ ∑ k, N k) (many : 6 < 2 * s + 3 * ∑ k, N k) {ε : ℝ} (ε0 : 0 < ε) {φ : K → ℝ} (h : ∀ k, |φ k| ≤ 1) : |ε ^ s * ∏ k, φ k ^ N k| ≤ (1 + ε) ^ s * ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|) := by
  have ne : (Finset.univ : Finset K).Nonempty := by
    by_contra n
    rw [Finset.not_nonempty_iff_eq_empty] at n
    rw [n, Finset.sum_empty] at one; omega
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => |φ k|) ne
  obtain ⟨z, hz⟩ : ∃ z, z = |φ l| := ⟨_, rfl⟩
  have z0 : 0 ≤ z := hz ▸ abs_nonneg _
  have z1 : z ≤ 1 := hz ▸ h l
  have p : ∏ k, |φ k| ^ N k ≤ z ^ ∑ k, N k := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hz ▸ hl k (Finset.mem_univ k)) _
  have big : z ^ 3 + ε * z ^ 2 + ε ^ 2 * z ≤ ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|) := hz ▸ Finset.single_le_sum (f := fun k => |φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|) (fun _ _ => by positivity) (Finset.mem_univ l)
  have le : ∀ {a b : ℕ}, a ≤ b → ε ^ a ≤ (1 + ε) ^ b := fun {a b} q => (pow_le_pow_left₀ ε0.le (by linarith) a).trans (pow_le_pow_right₀ (by linarith) q)
  rw [abs_mul, abs_of_pos (pow_pos ε0 s), Finset.abs_prod]
  simp only [abs_pow]
  refine (mul_le_mul_of_nonneg_left p (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left big (by positivity)))
  generalize ∑ k, N k = n at *
  have t₁ : 0 ≤ z ^ 3 := by positivity
  have t₂ : 0 ≤ ε * z ^ 2 := by positivity
  have t₃ : 0 ≤ ε ^ 2 * z := by positivity
  have e0 : 0 ≤ (1 + ε) ^ s := by positivity
  rcases (by omega : 3 ≤ n ∨ (n = 2 ∧ 1 ≤ s) ∨ (n = 1 ∧ 2 ≤ s)) with q | ⟨rfl, q⟩ | ⟨rfl, q⟩
  · exact mul_le_mul (le le_rfl) ((pow_le_pow_of_le_one z0 z1 q).trans (by linarith)) (by positivity) e0
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' q
    calc ε ^ (s + 1) * z ^ 2 = ε ^ s * (ε * z ^ 2) := by ring
      _ ≤ _ := mul_le_mul (le (by omega)) (by linarith) t₂ e0
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' q
    calc ε ^ (s + 2) * z ^ 1 = ε ^ s * (ε ^ 2 * z) := by ring
      _ ≤ _ := mul_le_mul (le (by omega)) (by linarith) t₃ e0

#print axioms weak
#print axioms emerges
#print axioms products
end Contents
