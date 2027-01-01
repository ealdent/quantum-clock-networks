import Remaining

/- **Quanta with random energies.** This page uses only what is usually said about the radiation of a black hole. On average the hole loses energy at the rate `k / E²`. The energy of a quantum is random, of any distribution, and its size is about the temperature, which is a constant divided by `E`. The chances of the next quantum depend on the hole as it is. Then the cube of the energy that is left shows the time for the whole life. The error is a constant divided by the square root of the entropy. What happens at the very end, where nobody knows the laws, may be left open. -/
namespace Hawking
open scoped InnerProductSpace
open Overall Histories OneTime Realclocks Emission Remaining ContinuousLinearMap

variable {σ : Type*} [Fintype σ]

/-- **A black hole that radiates.** `E i` is the energy of the hole in the state `i`. In a unit of time the hole goes from `i` to `j` with the chance `q i j`.

* `start`, `most`: it begins with the energy `M`, and it never has more.
* `lighter`: a quantum takes energy away.
* `loses`: on average the hole loses the energy `k / E²` in a unit of time.
* `quantum`: how much energy the quanta have. The mean of the square of their energy is at most `κ / E` times the mean of their energy. If the temperature is `1 / (8πG E)`, then `κ` is `1 / (8πG)` times a number, for instance about 3.8 for the light of a black body.
* `ended`: these laws hold as long as the energy is above `m`. Then the reading stops. What the hole does after that is left open. -/
structure Hole (E : σ → ℝ) (q : σ → σ → ℝ) (a : σ) (M k κ m : ℝ) : Prop where
  start : E a = M
  most : ∀ i, E i ≤ M
  pos : ∀ i, 0 ≤ E i
  end0 : 0 ≤ m
  rates : ∀ i j, 0 ≤ q i j
  lighter : ∀ i j, q i j ≠ 0 → E j ≤ E i
  loses : ∀ i, m < E i → ∑ j, q i j * (E i - E j) = k / E i ^ 2
  quantum : ∀ i, m < E i → ∑ j, q i j * (E i - E j) ^ 2 ≤ κ / E i * (k / E i ^ 2)
  ended : ∀ i, E i ≤ m → ∀ j, q i j = 0

/-- The time that is read from the energy: a hole of the energy `E` lives for `E³ / (3k)`, so the rest of the life `M³ / (3k)` has passed. -/
noncomputable def passed (E : σ → ℝ) (M k : ℝ) (i : σ) : ℝ := M ^ 3 / (3 * k) - E i ^ 3 / (3 * k)

variable {E : σ → ℝ} {q : σ → σ → ℝ} {a : σ} {M k κ m : ℝ}

/-- As long as the hole radiates, the time that is read moves on by one unit in a unit of time, except for a part `κ / E²`. -/
theorem Hole.even (h : Hole E q a M k κ m) (hk : 0 < k) {i : σ} (hi : m < E i) : 1 - κ / E i ^ 2 ≤ ∑ j, q i j * (passed E M k j - passed E M k i) ∧ ∑ j, q i j * (passed E M k j - passed E M k i) ≤ 1 := by
  have e0 : 0 < E i := h.end0.trans_lt hi
  have s : ∑ j, q i j * (passed E M k j - passed E M k i) = (3 * E i ^ 2 * ∑ j, q i j * (E i - E j) - ∑ j, q i j * ((E i - E j) ^ 2 * (2 * E i + E j))) / (3 * k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [passed, passed]
    field_simp
    ring
  have lo : 0 ≤ ∑ j, q i j * ((E i - E j) ^ 2 * (2 * E i + E j)) := Finset.sum_nonneg fun j _ => mul_nonneg (h.rates i j) (mul_nonneg (sq_nonneg _) (by linarith [h.pos j]))
  have hi' : ∑ j, q i j * ((E i - E j) ^ 2 * (2 * E i + E j)) ≤ 3 * E i * ∑ j, q i j * (E i - E j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases z : q i j = 0
    · simp [z]
    · have := mul_nonneg (mul_nonneg (h.rates i j) (sq_nonneg (E i - E j))) (sub_nonneg.mpr (h.lighter i j z))
      nlinarith
  have qu := mul_le_mul_of_nonneg_left (h.quantum i hi) (show 0 ≤ 3 * E i by linarith)
  have r : 3 * E i * (κ / E i * (k / E i ^ 2)) = 3 * k * (κ / E i ^ 2) := by field_simp
  have l : 3 * E i ^ 2 * (k / E i ^ 2) = 3 * k := by field_simp
  rw [s, h.loses i hi, l]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_one (by positivity)]
    linarith

/-- The mean square of the jumps of the time that is read. -/
theorem Hole.spread (h : Hole E q a M k κ m) (hk : 0 < k) (hκ : 0 ≤ κ) {i : σ} (hi : m < E i) : ∑ j, q i j * (passed E M k j - passed E M k i) ^ 2 ≤ κ * M / k := by
  have e0 : 0 < E i := h.end0.trans_lt hi
  calc _ ≤ ∑ j, E i ^ 4 / k ^ 2 * (q i j * (E i - E j) ^ 2) := Finset.sum_le_sum fun j _ => by
        by_cases z : q i j = 0
        · simp [z]
        · have l := h.lighter i j z
          have p := h.pos j
          have c0 : 0 ≤ passed E M k j - passed E M k i := by
            rw [passed, passed, sub_sub_sub_cancel_left, ← sub_div]
            exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p l 3)) (by positivity)
          have c1 : passed E M k j - passed E M k i ≤ E i ^ 2 / k * (E i - E j) := by
            rw [passed, passed, sub_sub_sub_cancel_left, ← sub_div, div_le_iff₀ (by positivity)]
            have : E i ^ 2 / k * (E i - E j) * (3 * k) = 3 * E i ^ 2 * (E i - E j) := by field_simp
            rw [this]
            nlinarith [mul_nonneg (sq_nonneg (E i - E j)) (show 0 ≤ 2 * E i + E j by linarith)]
          calc _ ≤ q i j * (E i ^ 2 / k * (E i - E j)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 c1 2) (h.rates i j)
            _ = _ := by ring
    _ = E i ^ 4 / k ^ 2 * ∑ j, q i j * (E i - E j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ E i ^ 4 / k ^ 2 * (κ / E i * (k / E i ^ 2)) := by gcongr; exact h.quantum i hi
    _ = κ * E i / k := by field_simp
    _ ≤ _ := by gcongr; exact h.most i

theorem Hole.passed_mem (h : Hole E q a M k κ m) (hk : 0 < k) (i : σ) : 0 ≤ passed E M k i ∧ passed E M k i ≤ M ^ 3 / (3 * k) := by
  have a := pow_le_pow_left₀ (h.pos i) (h.most i) 3
  have b := pow_nonneg (h.pos i) 3
  rw [passed, ← sub_div]
  exact ⟨div_nonneg (by linarith) (by positivity), by gcongr; linarith⟩

variable [DecidableEq σ] {p : σ → ℝ → ℝ} {T : ℝ}

/-- **The scatter for the whole life.** `T = M³ / (3k)`. At each time `t` of the life the mean square difference between the time that is read and `t` is at most `T² (9 κ / M² + 2 (m / M)³)`. The small errors in the law for the average add up during the life. They stay small because the hole can lose no more energy than it has. -/
theorem Hole.scatter (h : Hole E q a M k κ m) (c : Chances p q a) (hM : 0 < M) (hk : 0 < k) (hκ : 0 ≤ κ) (life : T = M ^ 3 / (3 * k)) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ∑ i, p i t * (passed E M k i - t) ^ 2 ≤ T ^ 2 * (9 * κ / M ^ 2 + 2 * (m / M) ^ 3) := by
  have T0 : 0 < T := by rw [life]; positivity
  have m0 := h.end0
  set w : ℝ := 2 * T * κ / k with hw
  have w0 : 0 ≤ w := by positivity
  set b : ℝ := κ * M / k + 2 * (T * (m / M) ^ 3) with hb
  have b0 : 0 ≤ b := by positivity
  let g : σ → ℝ → ℝ := fun i u => (passed E M k i - u) ^ 2 + w * E i
  have d : ∀ u, 0 ≤ u → HasDerivAt (fun u => ∑ i, p i u * g i u - b * u) (∑ i, ((∑ j, (p j u * q j i - p i u * q i j)) * g i u + p i u * (2 * (passed E M k i - u) * -1)) - b) u := fun u hu => by
    have e := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (c.flow i u hu).mul ((((hasDerivAt_id u).const_sub (passed E M k i)).pow 2).add_const (w * E i))
    have g := e.sub ((hasDerivAt_id u).const_mul b)
    simpa using g
  have n : ∀ u, 0 ≤ u → u ≤ T → ∑ i, ((∑ j, (p j u * q j i - p i u * q i j)) * g i u + p i u * (2 * (passed E M k i - u) * -1)) - b ≤ 0 := fun u hu uT => by
    rw [Finset.sum_add_distrib, turned (fun i => p i u) q fun i => g i u, ← Finset.sum_add_distrib, sub_nonpos]
    calc _ ≤ ∑ i, p i u * b := Finset.sum_le_sum fun i _ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (c.pos i u hu)
          have e : ∑ j, q i j * (g j u - g i u) = ∑ j, q i j * (passed E M k j - passed E M k i) ^ 2 + 2 * (passed E M k i - u) * ∑ j, q i j * (passed E M k j - passed E M k i) - w * ∑ j, q i j * (E i - E j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by simp only [g]; ring
          rw [e]
          have r := h.passed_mem hk i
          rw [← life] at r
          rcases le_or_gt (E i) m with z | z
          · have s : passed E M k i = T - E i ^ 3 / (3 * k) := by rw [passed, life]
            have y : E i ^ 3 / (3 * k) ≤ T * (m / M) ^ 3 := by
              rw [life, div_pow, div_mul_div_comm, mul_comm (3 * k), mul_div_mul_left _ _ (by positivity)]
              gcongr
              exact h.pos i
            have x : 0 ≤ κ * M / k := by positivity
            simp only [h.ended i z, zero_mul, Finset.sum_const_zero, mul_zero]
            rw [hb, s]
            linarith
          · have e0 : 0 < E i := m0.trans_lt z
            obtain ⟨l1, l2⟩ := h.even hk z
            have sp := h.spread hk hκ z
            rw [h.loses i z]
            set D := ∑ j, q i j * (passed E M k j - passed E M k i)
            have wk : w * (k / E i ^ 2) = 2 * T * (κ / E i ^ 2) := by rw [hw]; field_simp
            have a1 : (passed E M k i - u) * (D - 1) ≤ T * (κ / E i ^ 2) := by
              have k0 : 0 ≤ κ / E i ^ 2 := by positivity
              calc (passed E M k i - u) * (D - 1) = (u - passed E M k i) * (1 - D) := by ring
                _ ≤ T * (1 - D) := mul_le_mul_of_nonneg_right (by linarith [r.1]) (by linarith)
                _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) T0.le
            have a2 : 0 ≤ 2 * (T * (m / M) ^ 3) := by positivity
            rw [wk, hb]
            linarith
      _ = b := by rw [← Finset.sum_mul, c.total hu, one_mul]
  have mo : AntitoneOn (fun u => ∑ i, p i u * g i u - b * u) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (fun u hu => (d u hu.1).continuousAt.continuousWithinAt) (fun u hu => ?_) fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (d u hu.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(d u hu.1.le).deriv]
      exact n u hu.1.le hu.2.le
  have y := mo ⟨le_rfl, t0.trans tT⟩ ⟨t0, tT⟩ t0
  have z : ∑ i, p i 0 * g i 0 = w * M := by
    rw [Finset.sum_eq_single a (fun i _ hi => by rw [c.start, if_neg hi, zero_mul]) (by simp), c.start, if_pos rfl]
    simp [g, passed, h.start]
  have v : ∑ i, p i t * (passed E M k i - t) ^ 2 ≤ ∑ i, p i t * g i t := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg w0 (h.pos i))) (c.pos i t t0)
  beta_reduce at y
  rw [z] at y
  have f : w * M + b * T = T ^ 2 * (9 * κ / M ^ 2 + 2 * (m / M) ^ 3) := by
    have u : κ * M / k = T * (3 * κ / M ^ 2) := by rw [life]; field_simp
    have u' : w * M = T ^ 2 * (6 * κ / M ^ 2) := by
      calc w * M = 2 * T * (κ * M / k) := by rw [hw]; ring
        _ = _ := by rw [u]; ring
    rw [u', hb, u]
    ring
  have bt : b * t ≤ b * T := by gcongr
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {P : ℝ → σ → V →L[ℂ] V} {Φ : V}

theorem Hole.steady (h : Hole E q a M k κ m) (c : Chances p q a) (hM : 0 < M) (hk : 0 < k) (hκ : 0 ≤ κ) (life : T = M ^ 3 / (3 * k)) (one : ‖Φ‖ = 1) (reads : ∀ t, 0 ≤ t → t < T → Reading (P t)) (seen : ∀ t, 0 ≤ t → t < T → ∀ i, ‖P t i Φ‖ ^ 2 = p i t) : Steady P (passed E M k) Φ T (fun t => t) 1 (T ^ 2 * (9 * κ / M ^ 2 + 2 * (m / M) ^ 3)) where
  one := one
  reads := reads
  rate := one_pos
  grows s t _ _ _ := by rw [one_mul]
  scatter t t0 tT := by
    calc _ = ∑ i, p i t * (passed E M k i - t) ^ 2 := Finset.sum_congr rfl fun i _ => by rw [seen t t0 tT, mul_comm]
      _ ≤ _ := h.scatter c hM hk hκ life t0 tT.le

omit [Fintype σ] [DecidableEq σ] in
theorem error_eq (hT : 0 < T) (x : ℝ) : |2 * Real.pi / T| * √(T ^ 2 * x) / 1 = 2 * Real.pi * √x := by
  rw [abs_of_pos (by positivity), div_one, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le]
  field_simp

/-- **A black hole that radiates as Hawking's law says is a clock for its whole life, and alone it makes a time.** The assumptions are those of `Hole`, and nothing is assumed about the scatter. Let `e = 2π √(9 κ / M² + 2 (m / M)³)`. Then:

* At each time of the life the hand made from the energy that is left points at the right angle, up to `e`.
* Let `(K - 1) e < 1`. Then there is a universe without outside time in which nothing changes. Its state is exactly an equal sum of `K` moments that can be told apart perfectly and that are made from the hand of the hole alone. The movement takes each exactly to the next. In every moment the hole shows this moment, up to `(4 (K - 1) + 1) e + 2 / √K`. -/
theorem Hole.time [Fact (0 < T)] (h : Hole E q a M k κ m) (c : Chances p q a) (hM : 0 < M) (hk : 0 < k) (hκ : 0 ≤ κ) (life : T = M ^ 3 / (3 * k)) (one : ‖Φ‖ = 1) (reads : ∀ t, 0 ≤ t → t < T → Reading (P t)) (seen : ∀ t, 0 ≤ t → t < T → ∀ i, ‖P t i Φ‖ ^ 2 = p i t) {e : ℝ} (he : e = 2 * Real.pi * √(9 * κ / M ^ 2 + 2 * (m / M) ^ 3)) :
    (∀ t, 0 ≤ t → t < T → ‖dial (P t) (passed E M k) (fun t => t) T (2 * Real.pi / T) Φ - turn (2 * Real.pi / T * t) • Φ‖ ≤ e) ∧
    ∀ K : ℕ, K ≠ 0 → ((K : ℝ) - 1) * e < 1 → ∃ moment : ℝ → World (AddCircle T) V,
      (∀ t, slide t (same (T := T) Φ) = same Φ) ∧
      Orthonormal ℂ (fun k : Fin K => moment (2 * Real.pi * (k : ℕ) / K)) ∧
      same (T := T) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, slide t (moment θ) = moment (θ + 2 * Real.pi / T * t)) ∧
      ∀ θ, ‖whole (fun t => dial (P t) (passed E M k) (fun t => t) T (2 * Real.pi / T)) (moment θ) - turn θ • moment θ‖ ≤ (4 * (K - 1) + 1) * e + 2 / √K := by
  have hT : 0 < T := Fact.out
  have s := h.steady c hM hk hκ life one reads seen
  have d := error_eq hT (9 * κ / M ^ 2 + 2 * (m / M) ^ 3)
  rw [← he] at d
  refine ⟨fun t t0 tT => (s.shows _ t0 tT).trans_eq d, fun K hK fits => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := Itself.alone s (by positivity) ⟨1, by push_cast; field_simp⟩ hK d.symm fits
  exact ⟨_, a1, a2, a3, a4, a5⟩

omit [Fintype σ] [DecidableEq σ] in
/-- **In numbers.** Let `S = 4πG M²` be the entropy at the beginning, and let the quanta have about `y` times the temperature `1 / (8πG E)`, so `κ = y / (8πG)`. Then `9 κ / M²` is `9 y / (2 S)`. -/
theorem entropy {G S y : ℝ} (hG : 0 < G) (hM : 0 < M) (hS : S = 4 * Real.pi * G * M ^ 2) (hκ : κ = y / (8 * Real.pi * G)) : 9 * κ / M ^ 2 = 9 * y / (2 * S) := by
  rw [hS, hκ]
  field_simp
  ring

/-- **There are such holes.** The hole of `Remaining.hole` is one, with `κ = M² / N` and `m = 0`, for every number `N` of quanta. By `Remaining.chances` and `Remaining.pure` every table of this kind belongs to one pure state of hole and radiation. -/
theorem possible {N : ℕ} (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) : ∃ (E : Fin (N + 1) → ℝ) (q : Fin (N + 1) → Fin (N + 1) → ℝ), Hole E q 0 M k (M ^ 2 / N) 0 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have le : ∀ i : Fin (N + 1), ((i : ℕ) : ℝ) / N ≤ 1 := fun i => by
    rw [div_le_one n0]
    exact_mod_cast Nat.lt_succ_iff.mp i.2
  let E : Fin (N + 1) → ℝ := fun i => M * √(1 - (i : ℕ) / N)
  have sq : ∀ i, E i ^ 2 = M ^ 2 * (1 - (i : ℕ) / N) := fun i => by
    simp only [E]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (le i))]
  have E0 : ∀ i, 0 ≤ E i := fun i => by positivity
  have diff : ∀ i j : Fin (N + 1), (j : ℕ) = i + 1 → 0 < E i - E j ∧ (E i - E j) * E i ≤ M ^ 2 / N := fun i j e => by
    have ej : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast e
    have s : E i ^ 2 - E j ^ 2 = M ^ 2 / N := by rw [sq, sq, ej]; field_simp; ring
    have l : E j < E i := by
      refine lt_of_pow_lt_pow_left₀ 2 (E0 i) ?_
      have : 0 < M ^ 2 / N := by positivity
      linarith
    refine ⟨sub_pos.mpr l, ?_⟩
    rw [← s]
    nlinarith [mul_nonneg (sub_nonneg.mpr l.le) (E0 j)]
  let q : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j => if (j : ℕ) = i + 1 then k / E i ^ 2 / (E i - E j) else 0
  have alive : ∀ i, 0 < E i → (i : ℕ) + 1 < N + 1 := fun i hi => by
    by_contra z
    have : (i : ℕ) = N := by omega
    have : E i = 0 := by simp only [E]; rw [this, div_self n0.ne', sub_self, Real.sqrt_zero, mul_zero]
    linarith
  have one : ∀ i (f : Fin (N + 1) → ℝ) (hi : 0 < E i), ∑ j, q i j * f j = k / E i ^ 2 / (E i - E ⟨i + 1, alive i hi⟩) * f ⟨i + 1, alive i hi⟩ := fun i f hi => by
    rw [Finset.sum_eq_single ⟨i + 1, alive i hi⟩ (fun j _ hj => by simp only [q]; rw [if_neg fun e => hj (Fin.ext e), zero_mul]) (by simp)]
    simp only [q, if_true]
  refine ⟨E, q, by simp [E], fun i => ?_, E0, le_rfl, fun i j => ?_, fun i j z => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j => ?_⟩
  · refine mul_le_of_le_one_right hM.le (Real.sqrt_le_one.mpr ?_)
    have : (0 : ℝ) ≤ (i : ℕ) / N := by positivity
    linarith
  · simp only [q]
    split_ifs with e
    · exact div_nonneg (by positivity) (diff i j e).1.le
    · exact le_rfl
  · have e : (j : ℕ) = i + 1 := by
      by_contra e
      exact z (if_neg e)
    linarith [(diff i j e).1]
  · rw [one i (fun j => E i - E j) hi, div_mul_cancel₀ _ (diff i ⟨i + 1, alive i hi⟩ rfl).1.ne']
  · obtain ⟨d0, d1⟩ := diff i ⟨i + 1, alive i hi⟩ rfl
    rw [one i (fun j => (E i - E j) ^ 2) hi]
    set x := E i - E ⟨i + 1, alive i hi⟩
    calc k / E i ^ 2 / x * x ^ 2 = x * (k / E i ^ 2) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rwa [le_div_iff₀ hi]
  · have z : E i = 0 := le_antisymm hi (E0 i)
    simp only [q, z]
    split_ifs <;> simp

#print axioms Hole.even
#print axioms Hole.spread
#print axioms Hole.passed_mem
#print axioms Hole.scatter
#print axioms Hole.steady
#print axioms error_eq
#print axioms Hole.time
#print axioms entropy
#print axioms possible
end Hawking
