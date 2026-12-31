import Blank
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **What an evaporating black hole measures.** The hole gives off one quantum after the other. The page shows three things. If the chance of each quantum follows the number of states of the hole, the weight of a whole row of quanta depends on their total energy only. If the hole loses energy like a warm body in its own size, the own time that passes is the entropy that the hole loses, times a constant. And the quanta are records in a fixed order, with a last one, and their number is of the order of the entropy. -/
namespace Outflow
open scoped InnerProductSpace

/-- **One quantum after the other.** `n E` is the number of states of the hole with the energy `E`. Let every single quantum with the energy `ω i` come out with a chance of the number of states after it divided by the number before it. Then the chance of the whole row is the number of states at the end divided by the number at the beginning. So the own energy of the radiation, minus the logarithm of this chance, is the entropy that the hole has lost. It does not depend on the order or on the number of the quanta. -/
theorem chain {n : ℝ → ℝ} (pos : ∀ x, 0 < n x) (M : ℝ) (ω : ℕ → ℝ) (k : ℕ) :
    -Real.log (∏ i ∈ Finset.range k, n (M - ∑ j ∈ Finset.range (i + 1), ω j) / n (M - ∑ j ∈ Finset.range i, ω j)) = Real.log (n M) - Real.log (n (M - ∑ j ∈ Finset.range k, ω j)) := by
  have h : ∏ i ∈ Finset.range k, n (M - ∑ j ∈ Finset.range (i + 1), ω j) / n (M - ∑ j ∈ Finset.range i, ω j) = n (M - ∑ j ∈ Finset.range k, ω j) / n M := by
    induction k with
    | zero => simp [(pos M).ne']
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, div_mul_div_comm, mul_comm (n M), mul_div_mul_left _ _ (pos _).ne']
  rw [h, Real.log_div (pos _).ne' (pos _).ne']
  ring

/-- **The own time of an evaporating body is the entropy it loses.** `E t` is the energy at the outside time `t`, `T t` the temperature and `S` the entropy as a function of the energy. The body loses the energy `c * T²` in a unit of time. The own time `τ` runs with the outside time multiplied by the temperature. Then the own time that has passed, times `c`, is exactly the entropy that has been lost. -/
theorem clock {E T S τ : ℝ → ℝ} {c l : ℝ} (first : ∀ t ∈ Set.Icc 0 l, HasDerivAt S (T t)⁻¹ (E t)) (warm : ∀ t ∈ Set.Icc 0 l, T t ≠ 0) (loss : ∀ t ∈ Set.Icc 0 l, HasDerivAt E (-(c * T t ^ 2)) t) (own : ∀ t ∈ Set.Icc 0 l, HasDerivAt τ (T t) t) :
    ∀ t ∈ Set.Icc 0 l, c * (τ t - τ 0) = S (E 0) - S (E t) := by
  intro t ht
  have d : ∀ x ∈ Set.Icc 0 l, HasDerivAt (fun y => S (E y) + c * τ y) 0 x := fun x hx => by
    have a := ((first x hx).comp x (loss x hx)).add ((own x hx).const_mul c)
    have w := warm x hx
    rwa [show (T x)⁻¹ * -(c * T x ^ 2) + c * T x = 0 by field_simp; ring] at a
  have k := constant_of_has_deriv_right_zero (fun x hx => (d x hx).continuousAt.continuousWithinAt) (fun x hx => (d x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) t ht
  simp only at k
  linear_combination k

/-- The energy of a black hole that starts with `M` and loses `k / E²` in a unit of time. It is the third root of `M³ - 3kt`. -/
noncomputable def left (M k t : ℝ) : ℝ := Real.exp (Real.log (M ^ 3 - 3 * k * t) / 3)

theorem cube {M k t : ℝ} (h : 0 < M ^ 3 - 3 * k * t) : left M k t ^ 3 = M ^ 3 - 3 * k * t := by
  rw [left, ← Real.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (three_ne_zero), Real.exp_log h]

theorem falls {M k t : ℝ} (h : 0 < M ^ 3 - 3 * k * t) : HasDerivAt (left M k) (-(k / left M k t ^ 2)) t := by
  have a : HasDerivAt (fun t => M ^ 3 - 3 * k * t) (-(3 * k)) t := by simpa using ((hasDerivAt_id t).const_mul (3 * k)).const_sub (M ^ 3)
  have b := ((a.log h.ne').div_const 3).exp
  have p : left M k t ≠ 0 := (Real.exp_pos _).ne'
  refine b.congr_deriv ?_
  change left M k t * (-(3 * k) / (M ^ 3 - 3 * k * t) / 3) = _
  rw [← cube h]
  field_simp

/-- **The life of a black hole in its own time.** A black hole has the entropy `4πGE²` and the temperature `1 / (8πGE)`. It loses the energy `k / E²` in a unit of outside time, and it is gone after the outside time `M³ / (3k)`. At every moment before this, the own time that has passed is the entropy that has been lost divided by `64π²G²k`. So the whole life takes a finite own time, and it is proportional to the entropy at the beginning. -/
theorem life {G M k l : ℝ} (hG : 0 < G) (hk : 0 < k) (hM : 0 < M) (hl : 3 * k * l < M ^ 3) {τ : ℝ → ℝ} (own : ∀ t ∈ Set.Icc 0 l, HasDerivAt τ (8 * Real.pi * G * left M k t)⁻¹ t) :
    ∀ t ∈ Set.Icc 0 l, τ t - τ 0 = (4 * Real.pi * G * M ^ 2 - 4 * Real.pi * G * left M k t ^ 2) / (64 * Real.pi ^ 2 * G ^ 2 * k) := by
  have pos : ∀ t ∈ Set.Icc 0 l, 0 < M ^ 3 - 3 * k * t := fun t ht => by nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2 hk.le]
  have p : ∀ t, left M k t ≠ 0 := fun t => (Real.exp_pos _).ne'
  have pi := Real.pi_pos.ne'
  have start : left M k 0 = M := by
    rw [left, mul_zero, sub_zero, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ three_ne_zero, Real.exp_log hM]
  intro t ht
  have h := clock (E := left M k) (T := fun t => (8 * Real.pi * G * left M k t)⁻¹) (S := fun x => 4 * Real.pi * G * x ^ 2) (τ := τ) (c := 64 * Real.pi ^ 2 * G ^ 2 * k) (l := l)
    (fun t _ => by
      refine ((hasDerivAt_pow 2 (left M k t)).const_mul (4 * Real.pi * G)).congr_deriv ?_
      rw [inv_inv]
      push_cast
      ring)
    (fun t _ => inv_ne_zero (mul_ne_zero (by positivity) (p t)))
    (fun t ht => (falls (pos t ht)).congr_deriv (by have := p t; field_simp; ring)) own t ht
  rw [start] at h
  rw [eq_div_iff (by positivity)]
  linear_combination h

/-- Such an own time exists. -/
theorem runs {G M k t : ℝ} (hG : 0 < G) (hk : 0 < k) (h : 0 < M ^ 3 - 3 * k * t) : HasDerivAt (fun t => -(4 * Real.pi * G * left M k t ^ 2) / (64 * Real.pi ^ 2 * G ^ 2 * k)) (8 * Real.pi * G * left M k t)⁻¹ t := by
  have p : left M k t ≠ 0 := (Real.exp_pos _).ne'
  have pi := Real.pi_pos.ne'
  refine ((((falls h).pow 2).const_mul (4 * Real.pi * G)).neg.div_const (64 * Real.pi ^ 2 * G ^ 2 * k)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **In empty space the own time is not quite the outside time.** A real black hole has a barrier around it. A quantum with the energy `x`, measured in units of the temperature, gets out with the chance `Γ`. By Hawking's calculation the number of quanta in one mode outside then has the average `n = Γ / (exp x - 1)`, and each further quantum multiplies the weight by `n / (1 + n)`. So the own energy of one quantum is not `x`. It is larger by the logarithm of `(1 - (1 - Γ) exp (-x)) / Γ`. This lies between zero and `-log Γ`, and it is zero exactly if there is no barrier. -/
theorem barrier {x Γ : ℝ} (hx : 0 < x) (h0 : 0 < Γ) (h1 : Γ ≤ 1) :
    -Real.log (Γ / (Real.exp x - 1) / (1 + Γ / (Real.exp x - 1))) = x + Real.log ((1 - (1 - Γ) * Real.exp (-x)) / Γ) ∧
      0 ≤ Real.log ((1 - (1 - Γ) * Real.exp (-x)) / Γ) ∧ Real.log ((1 - (1 - Γ) * Real.exp (-x)) / Γ) ≤ -Real.log Γ ∧ (Real.log ((1 - (1 - Γ) * Real.exp (-x)) / Γ) = 0 ↔ Γ = 1) := by
  have y0 := Real.exp_pos (-x)
  have y1 : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have xy : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have ex : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  set y := Real.exp (-x) with hy
  have a0 : Γ ≤ 1 - (1 - Γ) * y := by nlinarith
  have a1 : 1 - (1 - Γ) * y ≤ 1 := by nlinarith
  have q1 : 1 ≤ (1 - (1 - Γ) * y) / Γ := (one_le_div h0).mpr a0
  refine ⟨?_, Real.log_nonneg q1, ?_, ?_⟩
  · have e : Γ / (Real.exp x - 1) / (1 + Γ / (Real.exp x - 1)) = (Real.exp x * ((1 - (1 - Γ) * y) / Γ))⁻¹ := by
      have d : Real.exp x - 1 + Γ ≠ 0 := by positivity
      have d' : 1 - (1 - Γ) * y ≠ 0 := (h0.trans_le a0).ne'
      have s : Real.exp x * (1 - (1 - Γ) * y) = Real.exp x - 1 + Γ := by linear_combination -(1 - Γ) * xy
      rw [← mul_div_assoc, s]
      field_simp
    rw [e, Real.log_inv, neg_neg, Real.log_mul (Real.exp_pos x).ne' (by positivity), Real.log_exp]
  · rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right a1 h0.le)
  · constructor
    · intro h
      have := Real.eq_one_of_pos_of_log_eq_zero (by positivity) h
      rw [div_eq_one_iff_eq h0.ne'] at this
      have z : (1 - Γ) * (1 - y) = 0 := by linear_combination this
      rcases mul_eq_zero.mp z with h | h <;> linarith
    · intro h
      rw [h]
      simp

/-- **How many quanta there are.** A black hole gives off `N` quanta. `E i` is its energy before the quantum `i`, and `8πG * E i` is one divided by its temperature. If every quantum has at most `α` times the temperature, there are at least as many quanta as the lost entropy divided by `α`. If every quantum has at least `β` times the temperature, there are at most twice the lost entropy divided by `β`. -/
theorem records {G α β : ℝ} (hG : 0 ≤ G) {E : ℕ → ℝ} {N : ℕ} (pos : ∀ i ≤ N, 0 ≤ E i) (down : ∀ i < N, E (i + 1) ≤ E i) (small : ∀ i < N, (E i - E (i + 1)) * (8 * Real.pi * G * E i) ≤ α) (large : ∀ i < N, β ≤ (E i - E (i + 1)) * (8 * Real.pi * G * E i)) :
    4 * Real.pi * G * E 0 ^ 2 - 4 * Real.pi * G * E N ^ 2 ≤ N * α ∧ N * (β / 2) ≤ 4 * Real.pi * G * E 0 ^ 2 - 4 * Real.pi * G * E N ^ 2 := by
  have k : 0 ≤ 4 * Real.pi * G := by have := Real.pi_pos.le; positivity
  have sum : ∑ i ∈ Finset.range N, (4 * Real.pi * G * E i ^ 2 - 4 * Real.pi * G * E (i + 1) ^ 2) = 4 * Real.pi * G * E 0 ^ 2 - 4 * Real.pi * G * E N ^ 2 := Finset.sum_range_sub' (fun i => 4 * Real.pi * G * E i ^ 2) N
  have c : ∀ x : ℝ, ∑ _i ∈ Finset.range N, x = N * x := fun x => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← sum, ← c, ← c]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    have := small i (Finset.mem_range.mp hi)
    nlinarith [mul_nonneg k (sq_nonneg (E i - E (i + 1)))]
  · refine Finset.sum_le_sum fun i hi => ?_
    have i' := Finset.mem_range.mp hi
    have := large i i'
    nlinarith [mul_nonneg k (mul_nonneg (sub_nonneg.mpr (down i i')) (pos (i + 1) i'))]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {κ : Type*} [Fintype κ]

/-- A quantity that has the value `f q` in the state `q`. -/
noncomputable def value (b : OrthonormalBasis κ ℂ V) (f : κ → ℝ) : V →L[ℂ] V := ∑ q, (f q : ℂ) • (innerSL ℂ (b q)).smulRight (b q)

theorem value_basis (b : OrthonormalBasis κ ℂ V) (f : κ → ℝ) (q : κ) : value b f (b q) = (f q : ℂ) • b q := by
  classical
  rw [value, ContinuousLinearMap.sum_apply, Finset.sum_eq_single q]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    simp
  · intro r _ h
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, b.orthonormal.2 h, zero_smul, smul_zero]
  · exact fun h => absurd (Finset.mem_univ q) h

variable {N : ℕ} (b : OrthonormalBasis (Fin (N + 1) × (Fin (N + 1) → Bool)) ℂ V) (E : ℕ → ℝ) (w : Fin (N + 1) → ℝ)

/-- The stage `k` of the evaporation: the hole has the energy `E k`, and exactly the quanta up to `k` are outside. The quantum `0` has no energy and only says that there is a hole. -/
noncomputable def stage (k : Fin (N + 1)) : V := (√(w k) : ℂ) • b (k, fun i => decide (i ≤ k))

/-- The energy of the hole and of all quanta outside. The quantum `i` takes the energy `E (i - 1) - E i` along. -/
noncomputable def total (q : Fin (N + 1) × (Fin (N + 1) → Bool)) : ℝ := E q.1 + ∑ i, if q.2 i then E ((i : ℕ) - 1) - E i else 0

/-- The question whether the quantum `i` is outside. It is a question about the radiation only. -/
noncomputable def outside (i : Fin (N + 1)) : V →L[ℂ] V := value b fun q => if q.2 i then 1 else 0

theorem total_stage (k : Fin (N + 1)) : total E (k, fun i => decide (i ≤ k)) = E 0 := by
  have t : ∀ n < N + 1, ∑ i ∈ Finset.range (N + 1), (if i ≤ n then E (i - 1) - E i else 0) = E 0 - E n := fun n hn => by
    rw [← Finset.sum_filter, show (Finset.range (N + 1)).filter (· ≤ n) = Finset.range (n + 1) by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_sub, sub_self, add_zero]
    exact Finset.sum_range_sub' E n
  have h := t k k.isLt
  rw [← Fin.sum_univ_eq_sum_range fun i => if i ≤ (k : ℕ) then E (i - 1) - E i else 0] at h
  rw [total]
  simp only [decide_eq_true_eq, Fin.le_def]
  rw [h]
  ring

/-- **A universe that never changes and contains an evaporation with a direction and a last moment.** The hole starts with the energy `E 0`, and `E i` is what is left after the quantum `i`. The state is a sum over all stages. It has exactly the total energy `E 0`, so it never changes. The quanta outside are records in the sense of `Blank`. So the state alone says which stage is earlier: whenever the quantum `j` is found outside, the quantum `i` is found too, exactly if `i ≤ j`. Each stage by itself also has the total energy `E 0`. So an energy that is just the sum over hole and quanta does not lead from one stage to the next. -/
theorem row (pos : ∀ k, 0 < w k) : Blank.Written (∑ k, stage b w k) (stage b w) (outside b) ∧ (∀ i j, outside b i (outside b j (∑ k, stage b w k)) = outside b j (∑ k, stage b w k) ↔ i ≤ j) ∧
    value b (total E) (∑ k, stage b w k) = (E 0 : ℂ) • ∑ k, stage b w k ∧ ∀ k, value b (total E) (stage b w k) = (E 0 : ℂ) • stage b w k := by
  have e : ∀ k, value b (total E) (stage b w k) = (E 0 : ℂ) • stage b w k := fun k => by rw [stage, map_smul, value_basis, total_stage, smul_comm]
  have h : Blank.Written (∑ k, stage b w k) (stage b w) (outside b) := by
    refine ⟨rfl, fun k l ne => ?_, fun i k g => ?_, fun i k g => ?_, fun k => ?_⟩
    · rw [stage, stage, inner_smul_left, inner_smul_right, b.orthonormal.2 (fun x => ne (congrArg Prod.fst x)), mul_zero, mul_zero]
    · rw [stage, map_smul, outside, value_basis]
      simp [g]
    · rw [stage, map_smul, outside, value_basis]
      simp [not_le.mpr g]
    · exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos k)).ne') (norm_ne_zero_iff.mp (by rw [b.orthonormal.1]; exact one_ne_zero))
  exact ⟨h, Blank.before h, by rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => e k, e⟩

#print axioms chain
#print axioms clock
#print axioms cube
#print axioms falls
#print axioms life
#print axioms runs
#print axioms barrier
#print axioms records
#print axioms value_basis
#print axioms total_stage
#print axioms row
end Outflow
