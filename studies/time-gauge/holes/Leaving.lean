import Emission
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **Quanta that leave one by one, each by its own chance.** This is the simplest model of the emission of a black hole. Each of `N` quanta is inside at first and leaves at a random time, and the quanta do not know of each other. What is outside, by number or by energy, is then a clock. If the reading is the number, its error is of the order `1 / √N`. The model meets all conditions of `Emission.Steady`. -/
namespace Leaving
open scoped InnerProductSpace ComplexConjugate
open OneTime Emission ContinuousLinearMap

section chance
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- A sum over all combinations of a product is the product of the sums. -/
theorem product (h : ι → β → ℝ) : ∑ x : ι → β, ∏ i, h i (x i) = ∏ i, ∑ b, h i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **The scatter of a sum of independent parts.** The part `i` has the outcome `b` with the weight `w i b`, and then it adds `f i b`. On average it adds nothing. Then the mean square of the sum is the sum of the mean squares. -/
theorem scatter (w f : ι → β → ℝ) (one : ∀ i, ∑ b, w i b = 1) (none : ∀ i, ∑ b, w i b * f i b = 0) : ∑ x : ι → β, (∏ i, w i (x i)) * (∑ i, f i (x i)) ^ 2 = ∑ i, ∑ b, w i b * f i b ^ 2 := by
  have pair : ∀ i j, ∑ x : ι → β, (∏ k, w k (x k)) * (f i (x i) * f j (x j)) = if i = j then ∑ b, w i b * f i b ^ 2 else 0 := fun i j => by
    have e : ∀ x : ι → β, (∏ k, w k (x k)) * (f i (x i) * f j (x j)) = ∏ k, w k (x k) * ((if k = i then f i (x k) else 1) * if k = j then f j (x k) else 1) := fun x => by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' , Finset.prod_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun x _ => e x, product fun k b => w k b * ((if k = i then f i b else 1) * if k = j then f j b else 1)]
    split_ifs with q
    · subst q
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk, one]) (by simp)]
      simp only [if_true, ← sq]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [q, none]
  have e : ∀ x : ι → β, (∏ i, w i (x i)) * (∑ i, f i (x i)) ^ 2 = ∑ i, ∑ j, (∏ k, w k (x k)) * (f i (x i) * f j (x j)) := fun x => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => pair i j]
  simp

/-- The weight of a pattern: `b i` says whether the quantum `i` is outside, and `p i` is the chance for this. -/
def weight (p : ι → ℝ) (b : ι → Bool) : ℝ := ∏ i, if b i then p i else 1 - p i

/-- What the quanta outside are worth together, if the quantum `i` is worth `g i`. If each is worth one, this is their number. If `g i` is the energy of the quantum `i`, this is the energy outside. -/
def worth (g : ι → ℝ) (b : ι → Bool) : ℝ := ∑ i, if b i then g i else 0

theorem weight_one (p : ι → ℝ) : ∑ b, weight p b = 1 := by
  simp only [weight]
  rw [product fun i (c : Bool) => if c then p i else 1 - p i]
  simp

/-- **The scatter of what is outside.** The mean square difference from any number `m` is `∑ g² p (1 - p)`, plus the square of the difference between `m` and the average `∑ g p`. -/
theorem worth_scatter (g p : ι → ℝ) (m : ℝ) : ∑ b, (worth g b - m) ^ 2 * weight p b = ∑ i, g i ^ 2 * (p i * (1 - p i)) + (∑ i, g i * p i - m) ^ 2 := by
  set f : ι → Bool → ℝ := fun i c => (if c then g i else 0) - g i * p i with hf
  have o : ∀ i, ∑ c : Bool, (if c then p i else 1 - p i) = 1 := fun i => by simp
  have z : ∀ i, ∑ c : Bool, (if c then p i else 1 - p i) * f i c = 0 := fun i => by simp [hf]; ring
  have a := scatter (fun i (c : Bool) => if c then p i else 1 - p i) f o z
  have s : ∀ b : ι → Bool, ∑ i, f i (b i) = worth g b - ∑ i, g i * p i := fun b => by rw [worth, ← Finset.sum_sub_distrib]
  have mean : ∑ b, weight p b * (worth g b - ∑ i, g i * p i) = 0 := by
    have e : ∀ b : ι → Bool, weight p b * (worth g b - ∑ i, g i * p i) = ∑ j, ∏ i, (if b i then p i else 1 - p i) * if i = j then f j (b i) else 1 := fun b => by
      rw [weight, ← s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [product fun i (c : Bool) => (if c then p i else 1 - p i) * if i = j then f j c else 1]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using z j)
  have b : ∑ i, ∑ c : Bool, (if c then p i else 1 - p i) * f i c ^ 2 = ∑ i, g i ^ 2 * (p i * (1 - p i)) := Finset.sum_congr rfl fun i _ => by simp [hf]; ring
  have c : ∀ b : ι → Bool, (worth g b - m) ^ 2 * weight p b = (∏ i, if b i then p i else 1 - p i) * (∑ i, f i (b i)) ^ 2 + (2 * (∑ i, g i * p i - m)) * (weight p b * (worth g b - ∑ i, g i * p i)) + (∑ i, g i * p i - m) ^ 2 * weight p b := fun b => by
    rw [s, ← weight]
    ring
  rw [Finset.sum_congr rfl fun b _ => c b, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mean, weight_one, a, b]
  ring

end chance

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The quanta leave independently.** The reading `Q t` says which quanta are outside at the time `t`. The chance for the quantum `i` is `p i t`, and the chances of different quanta multiply. The chances may be different for different quanta and may depend on the time in any way. -/
structure Independent (Q : ℝ → (ι → Bool) → V →L[ℂ] V) (Φ : V) (T : ℝ) (p : ι → ℝ → ℝ) : Prop where
  one : ‖Φ‖ = 1
  reads : ∀ t, 0 ≤ t → t < T → Reading (Q t)
  chances : ∀ t, 0 ≤ t → t < T → ∀ b, ‖Q t b Φ‖ ^ 2 = weight (fun i => p i t) b

/-- **Independent quanta are a steady emission.** The quantum `i` is worth `g i`. Let the average of what is outside differ from `m t` by at most `e`, and let `m` grow at least at the rate `r`. Then what is outside scatters around `m t` by a mean square of at most `∑ g² / 4 + e²`. For the number of `N` quanta this is `N / 4 + e²`. -/
theorem Independent.steady {Q : ℝ → (ι → Bool) → V →L[ℂ] V} {Φ : V} {T : ℝ} {p : ι → ℝ → ℝ} (h : Independent Q Φ T p) (g : ι → ℝ) {m : ℝ → ℝ} {r e : ℝ} (rate : 0 < r) (grows : ∀ s t, 0 ≤ s → s ≤ t → t < T → r * (t - s) ≤ m t - m s) (near : ∀ t, 0 ≤ t → t < T → |∑ i, g i * p i t - m t| ≤ e) : Steady Q (worth g) Φ T m r ((∑ i, g i ^ 2) / 4 + e ^ 2) where
  one := h.one
  reads := h.reads
  rate := rate
  grows := grows
  scatter t t0 tT := by
    simp only [h.chances t t0 tT]
    rw [worth_scatter]
    refine add_le_add ?_ (sq_le_sq' (abs_le.mp (near t t0 tT)).1 (abs_le.mp (near t t0 tT)).2)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => by nlinarith [mul_nonneg (sq_nonneg (g i)) (sq_nonneg (p i t - 1 / 2))]

end general

section example_
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The states of the quanta. A basis state says for each quantum at which of `n` equal steps of the stretch it leaves the hole. -/
abbrev Steps (ι : Type*) (n : ℕ) := EuclideanSpace ℂ (ι → Fin n)

omit [DecidableEq ι] [NeZero n] in
/-- The operator that multiplies the amplitude of each basis state by a number. -/
noncomputable def times (g : (ι → Fin n) → ℂ) : Steps ι n →L[ℂ] Steps ι n :=
  LinearMap.toContinuousLinearMap { toFun := fun f => WithLp.toLp 2 fun x => g x * f x, map_add' := fun f h => by ext x; simp [mul_add], map_smul' := fun c f => by ext x; simp [mul_left_comm] }

omit [NeZero n] in
theorem times_apply (g : (ι → Fin n) → ℂ) (f : Steps ι n) (x : ι → Fin n) : times g f x = g x * f x := rfl

/-- Which quanta are outside at the time `t`: those that leave at a step before `t`. -/
noncomputable def pattern (T t : ℝ) (x : ι → Fin n) : ι → Bool := fun i => decide (((x i).val : ℝ) < n * t / T)

/-- The reading of what is outside at the time `t`. -/
noncomputable def seen (T t : ℝ) (b : ι → Bool) : Steps ι n →L[ℂ] Steps ι n := times fun x => if pattern T t x = b then 1 else 0

/-- **The state of the hole and its radiation.** It is one pure state: an equal sum over all possible times at which the quanta leave. -/
noncomputable def whole (ι : Type*) [Fintype ι] (n : ℕ) [NeZero n] : Steps ι n := WithLp.toLp 2 fun _ => (((√((n : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ)

omit [NeZero n] in
theorem seen_reading (T t : ℝ) : Reading (seen (ι := ι) (n := n) T t) where
  apart b c hbc v w := by
    simp only [seen, PiLp.inner_apply, times_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : pattern T t x = b
    · simp [h, hbc]
    · simp [h]
  whole v := by
    ext x
    show EuclideanSpace.proj (𝕜 := ℂ) x (∑ b, seen T t b v) = v x
    rw [map_sum]
    show ∑ b, (if pattern T t x = b then 1 else 0) * v x = v x
    simp

omit [NeZero n] in
/-- Readings at different times can be exchanged. Reading what is outside does not disturb a later reading. -/
theorem seen_free (T s t : ℝ) (b c : ι → Bool) : seen (n := n) T s b * seen T t c = seen T t c * seen T s b := by
  ext v x
  simp only [seen, ContinuousLinearMap.mul_apply, times_apply]
  ring

/-- The chance that a quantum has left before the time `t`. -/
noncomputable def chance (n : ℕ) [NeZero n] (T t : ℝ) : ℝ := ∑ y : Fin n, (n : ℝ)⁻¹ * if (y.val : ℝ) < n * t / T then 1 else 0

theorem n_pos (n : ℕ) [NeZero n] : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

theorem seen_weight (T t : ℝ) (b : ι → Bool) : ‖seen T t b (whole ι n)‖ ^ 2 = weight (fun _ => chance n T t) b := by
  have n0 := n_pos n
  have e : ∀ x : ι → Fin n, ‖seen T t b (whole ι n) x‖ ^ 2 = ∏ i, (n : ℝ)⁻¹ * if decide (((x i).val : ℝ) < n * t / T) = b i then 1 else 0 := fun x => by
    have c : seen T t b (whole ι n) x = (if pattern T t x = b then 1 else 0) * (((√((n : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) := rfl
    rw [c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_pow, mul_comm]
    congr 1
    by_cases h : pattern T t x = b
    · rw [if_pos h, Finset.prod_eq_one (f := fun i => if decide (((x i).val : ℝ) < n * t / T) = b i then (1 : ℝ) else 0) fun i _ => if_pos (congrFun h i)]
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
      simp
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun x _ => e x, product fun i (y : Fin n) => (n : ℝ)⁻¹ * if decide ((y.val : ℝ) < n * t / T) = b i then 1 else 0, weight]
  refine Finset.prod_congr rfl fun i _ => ?_
  have total : ∑ _y : Fin n, (n : ℝ)⁻¹ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ n0.ne']
  cases h : b i
  · rw [if_neg (by simp), chance, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans total
    by_cases q : (y.val : ℝ) < n * t / T <;> simp only [q, decide_true, decide_false, if_true, if_false, reduceCtorEq] <;> ring
  · rw [if_pos rfl, chance]
    simp

/-- The chance is the number of the steps before `t`, divided by `n`. -/
theorem chance_eq {T t : ℝ} (t0 : 0 ≤ t) (tT : t < T) : chance n T t = (n : ℝ)⁻¹ * ⌈(n : ℝ) * t / T⌉₊ := by
  have T0 : 0 < T := t0.trans_lt tT
  set u := (n : ℝ) * t / T with hu
  have un : u ≤ n := by rw [hu, div_le_iff₀ T0]; gcongr
  have a : ∑ y : Fin n, (if (y.val : ℝ) < u then (1 : ℝ) else 0) = ⌈u⌉₊ := by
    calc _ = ∑ k ∈ Finset.range n, if (k : ℝ) < u then (1 : ℝ) else 0 := Fin.sum_univ_eq_sum_range (fun k => if (k : ℝ) < u then (1 : ℝ) else 0) n
      _ = ((Finset.range n).filter fun k : ℕ => (k : ℝ) < u).card := by rw [Finset.card_filter]; push_cast; rfl
      _ = (Finset.range ⌈u⌉₊).card := by
          congr 2
          ext k
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Nat.lt_ceil]
          exact ⟨fun h => h.2, fun h => ⟨by exact_mod_cast h.trans_le un, h⟩⟩
      _ = _ := by rw [Finset.card_range]
  rw [chance, ← Finset.mul_sum, a]

/-- The chance grows evenly, up to one step. -/
theorem chance_near {T t : ℝ} (t0 : 0 ≤ t) (tT : t < T) : |chance n T t - t / T| ≤ (n : ℝ)⁻¹ := by
  have n0 := n_pos n
  have T0 : 0 < T := t0.trans_lt tT
  have u0 : 0 ≤ (n : ℝ) * t / T := by positivity
  have b : chance n T t - t / T = (n : ℝ)⁻¹ * (⌈(n : ℝ) * t / T⌉₊ - (n : ℝ) * t / T) := by
    rw [chance_eq t0 tT]
    field_simp
  rw [b, abs_mul, abs_of_pos (inv_pos.mpr n0)]
  refine mul_le_of_le_one_right (inv_pos.mpr n0).le (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [Nat.le_ceil ((n : ℝ) * t / T)]
  · linarith [Nat.ceil_lt_add_one u0]

/-- At the steps the chance is exactly `t / T`. -/
theorem chance_step {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : k < n) : chance n T (k * T / n) = k * T / n / T := by
  have n0 := n_pos n
  have e : (n : ℝ) * (k * T / n) / T = k := by field_simp
  have l : (k : ℝ) * T / n < T := by rw [div_lt_iff₀ n0, mul_comm]; gcongr
  rw [chance_eq (by positivity) l, e, Nat.ceil_natCast]
  field_simp

theorem whole_one : ‖whole ι n‖ = 1 := by
  have h := (seen_reading (ι := ι) (n := n) 1 0).total (whole ι n)
  simp only [seen_weight, weight_one] at h
  exact ((sq_eq_sq₀ zero_le_one (norm_nonneg _)).mp (by rw [one_pow]; exact h)).symm

theorem independent (T : ℝ) : Independent (seen T) (whole ι n) T fun _ => chance n T where
  one := whole_one
  reads t _ _ := seen_reading T t
  chances t _ _ b := seen_weight T t b

/-- **The example.** Each quantum leaves the hole at one of `n` equal steps of the stretch `T`, independently and evenly. The quanta are worth `G` together. Then `G t / T` is expected outside at the time `t`, and the scatter is at most `∑ g² / 4 + (G / n)²`. -/
theorem steady {T G : ℝ} (hT : 0 < T) (g : ι → ℝ) (hG : ∑ i, g i = G) (G0 : 0 < G) : Steady (seen (ι := ι) (n := n) T) (worth g) (whole ι n) T (fun t => G / T * t) (G / T) ((∑ i, g i ^ 2) / 4 + (G / n) ^ 2) := by
  have grows : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T → G / T * (t - s) ≤ G / T * t - G / T * s := fun s t _ _ _ => by rw [mul_sub]
  refine Independent.steady (m := fun t => G / T * t) (e := G / n) (independent (ι := ι) (n := n) T) g (by positivity) grows fun t t0 tT => ?_
  beta_reduce
  rw [← Finset.sum_mul, hG, show G * chance n T t - G / T * t = G * (chance n T t - t / T) by ring, abs_mul, abs_of_pos G0, div_eq_mul_inv G (n : ℝ)]
  gcongr
  exact chance_near t0 tT

end example_

#print axioms product
#print axioms scatter
#print axioms weight_one
#print axioms worth_scatter
#print axioms Independent.steady
#print axioms times_apply
#print axioms seen_reading
#print axioms seen_free
#print axioms n_pos
#print axioms seen_weight
#print axioms chance_eq
#print axioms chance_near
#print axioms chance_step
#print axioms whole_one
#print axioms independent
#print axioms steady
end Leaving
