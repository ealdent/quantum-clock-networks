import Heavier

/- **All waves together.** The bounds on single waves give a bound on the energy of all of them on the state. If the coupling is below one, this bound is better than the one that went in,
   and so there is one bound for all later sizes. -/
namespace Circle
open Complex Set Filter Topology Fields Budget Hush Realm Follow Driven Single Heavier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o M : ℕ} {x y : ℝ → E} {N N₂ D : ℝ}

/-- The growing part x + i y and the shrinking part x - i y. -/
noncomputable def side (x y : ℝ → E) (σ : Bool) (s : ℝ) : E := x s + (World.sg σ * I) • y s

theorem side_le (x y : ℝ → E) (σ : Bool) (s : ℝ) : ‖side x y σ s‖ ≤ ‖x s‖ + ‖y s‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  cases σ <;> simp [World.sg, norm_smul]

/-- The state is its companion for wave i, and the two parts that are quiet. -/
theorem split (i : ℕ) (s : ℝ) : x s = X (ls U i) (ms U i) x y s + ((1 / 2 : ℂ) • U.p true i s (side x y true s) + (1 / 2 : ℂ) • U.p false i s (side x y false s)) := by
  simp only [X, ls, ms, Hush.el, Hush.em, side, World.sg, if_true, Bool.false_eq_true, if_false, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul]
  module

theorem leaves (h : U.Holds) {n i : ℕ} (il : i ≤ n) {s : ℝ} (hs : s ∈ U.D n) (σ : Bool) :
    ‖(1 - U.p σ i s) (side x y σ s)‖ ≤ ‖X (ls U i) (ms U i) x y s‖ + ‖Y (U.T n) (ls U i) (ms U i) x y s‖ + ‖U.T n s (x s)‖ + U.ε i s * (‖x s‖ + ‖y s‖) := by
  have li := h.into il hs
  obtain ⟨-, -, c2, -⟩ := h.others il hs
  have a := h.quiet true i s li
  have b := h.quiet false i s li
  have g := left_le (T := U.T n) (x := x) (y := y) (s := s) (l := ls U i) (m := ms U i) rfl rfl (h.ε0 (h.pos hs.1)) (h.symK i s li) (h.symK' i s li) a.plain b.plain a.asks b.asks (c2 true) (c2 false)
  cases σ
  · have e : side x y false s = x s - I • y s := by simp [side, World.sg]; abel
    rw [e]; exact g.2
  · have e : side x y true s = x s + I • y s := by simp [side, World.sg]
    rw [e]; exact g.1

/-- What the quiet parts of all waves do to the state, for their energies and for the rates of change. -/
theorem crowd (h : U.Holds) (u : Under U o M x y N D) {a : ℝ} (a0 : 0 ≤ a) {n : ℕ} (l : o ≤ n) (lM : n < M) {s : ℝ} (hs : s ∈ U.D n)
    (one : ∀ i, i ≤ n → ‖X (ls U i) (ms U i) x y s‖ + ‖Y (U.T n) (ls U i) (ms U i) x y s‖ ≤ 2 * a / U.S i * s ^ (1 / 12 : ℝ)) (σ : Bool) {A : ℕ → Op E} {δ : ℝ} (δ0 : 0 ≤ δ)
    (none : ∀ i, i ≤ n → U.p σ i s * A i * U.p σ i s = 0) (le : ∀ i, i ≤ n → Bd (A i * U.p σ i s) (δ * U.ε i s)) (Ap : ∀ i, i ≤ n → ∀ j, j ≤ n → i ≠ j → Commute (A i) (U.p σ j s)) :
    ‖∑ i ∈ Finset.range (n + 1), (A i * U.p σ i s) (side x y σ s)‖ ≤ δ * ((Real.sqrt (3 * U.ν) * U.e * N + 12 * U.e * U.ν * a + 3 / 2 * U.e * U.ν * D + 3 * U.e ^ 2 * U.ν * N / U.S 0) * s ^ (1 / 12 : ℝ) / s) := by
  have p := h.pos hs.1; have e0 := h.e0; have ν0 := h.ν0; have N0 := u.N0; have D0 := u.D0; have S0 := h.S0
  have g : ∀ i ∈ Finset.range (n + 1), i ≤ n := fun i hi => by have := Finset.mem_range.mp hi; omega
  have w : ∀ i, 0 ≤ U.ε i s := fun i => h.ε0 p
  obtain ⟨s1, s2, s3, -⟩ := h.sums hs.1
  have t0 := Real.rpow_pos_of_pos p (1 / 12 : ℝ)
  have b0 := u.size n l s hs
  have b1 := u.one n l lM s hs
  set t := s ^ (1 / 12 : ℝ) with ht
  have k := many (Finset.range (n + 1)) (A := A) (p := fun i => U.p σ i s) (a := fun i => δ * U.ε i s) (side x y σ s) (fun i _ => mul_nonneg δ0 (w i)) (fun i hi => (h.quiet σ i s (h.into (g i hi) hs)).asks) (fun i hi => none i (g i hi)) (fun i hi => le i (g i hi))
    (fun i hi j hj ne => Ap i (g i hi) j (g j hj) ne) (fun i hi j hj ne => h.pp σ σ i j ne s s (h.into (g i hi) hs) (h.into (g j hj) hs))
  have r1 : Real.sqrt (∑ i ∈ Finset.range (n + 1), (δ * U.ε i s) ^ 2) ≤ δ * (Real.sqrt (3 * U.ν) * U.e / s) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc _ = δ ^ 2 * ∑ i ∈ Finset.range (n + 1), U.ε i s ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ δ ^ 2 * (3 * U.e ^ 2 * U.ν / s ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have r2 : ∑ i ∈ Finset.range (n + 1), δ * U.ε i s * ‖(1 - U.p σ i s) (side x y σ s)‖ ≤ δ * (t * (2 * a * (6 * U.e * U.ν / s) + D / s * (3 / 2 * U.e * U.ν) + N * (3 * U.e ^ 2 * U.ν / s ^ 2))) := by
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), δ * (t * (2 * a * (U.ε i s / U.S i) + D / s * U.ε i s + N * U.ε i s ^ 2)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have f := leaves (x := x) (y := y) h (g i hi) hs σ
          have f2 := one i (g i hi)
          have f3 : U.ε i s * (‖x s‖ + ‖y s‖) ≤ U.ε i s * (N * t) := mul_le_mul_of_nonneg_left b0 (w i)
          calc _ ≤ δ * U.ε i s * (2 * a / U.S i * t + D * t / s + U.ε i s * (N * t)) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg δ0 (w i))
            _ = _ := by ring
      _ = δ * (t * (2 * a * ∑ i ∈ Finset.range (n + 1), U.ε i s / U.S i + D / s * ∑ i ∈ Finset.range (n + 1), U.ε i s + N * ∑ i ∈ Finset.range (n + 1), U.ε i s ^ 2)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
  have last : N * (3 * U.e ^ 2 * U.ν / s ^ 2) ≤ 3 * U.e ^ 2 * U.ν * N / U.S 0 / s := by
    rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : U.S 0 * s ≤ s ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right s0 p.le
    calc _ = 3 * U.e ^ 2 * U.ν * N * (U.S 0 * s) := by ring
      _ ≤ _ := by gcongr
  refine k.trans ?_
  calc _ ≤ δ * (Real.sqrt (3 * U.ν) * U.e / s) * (N * t) + δ * (t * (2 * a * (6 * U.e * U.ν / s) + D / s * (3 / 2 * U.e * U.ν) + N * (3 * U.e ^ 2 * U.ν / s ^ 2))) := add_le_add (mul_le_mul r1 ((side_le x y σ s).trans b0) (norm_nonneg _) (by positivity)) r2
    _ ≤ δ * (Real.sqrt (3 * U.ν) * U.e / s) * (N * t) + δ * (t * (2 * a * (6 * U.e * U.ν / s) + D / s * (3 / 2 * U.e * U.ν) + 3 * U.e ^ 2 * U.ν * N / U.S 0 / s)) := by gcongr
    _ = _ := by ring

/-- The energy of all waves on the state, from what is known about each. -/
noncomputable def total (U : World E) (N N₂ D a b : ℝ) : ℝ :=
  24 * U.ν * b + (Real.sqrt (3 * U.ν) * U.e * N + 12 * U.e * U.ν * a + 3 / 2 * U.e * U.ν * D + 3 * U.e ^ 2 * U.ν * N / U.S 0) + N₂ / (U.k ^ 2 * U.S 0)

theorem whole (h : U.Holds) (u : Under U o M x y N D) (N20 : 0 ≤ N₂) (size₂ : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖U.H (x s)‖ ≤ N₂ * s ^ (1 / 12 : ℝ)) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {n : ℕ} (l : o ≤ n) (lM : n < M) {s : ℝ} (hs : s ∈ U.D n)
    (one : ∀ i, i ≤ n → ‖X (ls U i) (ms U i) x y s‖ + ‖Y (U.T n) (ls U i) (ms U i) x y s‖ ≤ 2 * a / U.S i * s ^ (1 / 12 : ℝ)) (two : ∀ i, i ≤ n → ‖U.W i s (X (ls U i) (ms U i) x y s)‖ ≤ 2 * b * U.S i ^ (-(11 / 6) : ℝ) * s ^ (-(13 / 12) : ℝ)) :
    ‖U.T n s (x s)‖ ≤ total U N N₂ D a b * s ^ (1 / 12 : ℝ) / s ∧ ‖U.T' n s (x s)‖ ≤ (U.r + 2) * total U N N₂ D a b * s ^ (1 / 12 : ℝ) / s ^ 2 := by
  have p := h.pos hs.1; have e0 := h.e0; have ν0 := h.ν0; have N0 := u.N0; have D0 := u.D0; have S0 := h.S0; have k0 := h.k0; have r0 := h.r0
  have g : ∀ i ∈ Finset.range (n + 1), i ≤ n := fun i hi => by have := Finset.mem_range.mp hi; omega
  have ins : ∀ i, i ≤ n → U.S i ≤ s := fun i hi => h.into hi hs
  have t0 := Real.rpow_pos_of_pos p (1 / 12 : ℝ)
  set t := s ^ (1 / 12 : ℝ) with ht
  set C := Real.sqrt (3 * U.ν) * U.e * N + 12 * U.e * U.ν * a + 3 / 2 * U.e * U.ν * D + 3 * U.e ^ 2 * U.ν * N / U.S 0 with hC
  have C0 : 0 ≤ C := by positivity
  -- the general step
  have go : ∀ (A : ℕ → Op E) (β δ : ℝ), 0 ≤ δ → 0 ≤ β → (∀ i, i ≤ n → ∀ v, ‖A i v‖ ≤ δ * ‖U.W i s v‖) → (∀ σ i, i ≤ n → U.p σ i s * A i * U.p σ i s = 0) → (∀ σ i, i ≤ n → Bd (A i * U.p σ i s) (δ * U.ε i s)) →
      (∀ σ i, i ≤ n → ∀ j, j ≤ n → i ≠ j → Commute (A i) (U.p σ j s)) → ‖∑ i ∈ Finset.range (n + 1), A i (x s) + (β : ℂ) • U.H (x s)‖ ≤ δ * ((24 * U.ν * b + C) * t / s) + β * (N₂ * t) := fun A β δ δ0 β0 f1 f2 f3 f4 => by
    have k := fun σ => crowd h u a0 l lM hs one σ δ0 (f2 σ) (f3 σ) (f4 σ)
    have e : ∑ i ∈ Finset.range (n + 1), A i (x s) = ∑ i ∈ Finset.range (n + 1), A i (X (ls U i) (ms U i) x y s) +
        ((1 / 2 : ℂ) • ∑ i ∈ Finset.range (n + 1), (A i * U.p true i s) (side x y true s) + (1 / 2 : ℂ) • ∑ i ∈ Finset.range (n + 1), (A i * U.p false i s) (side x y false s)) := by
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [split (U := U) (x := x) (y := y) i s]
      simp only [map_add, map_smul, Module.End.mul_apply]
    have m : ‖∑ i ∈ Finset.range (n + 1), A i (X (ls U i) (ms U i) x y s)‖ ≤ δ * (24 * U.ν * b * t / s) := by
      have s4 := (h.sums hs.1).2.2.2
      have e1 : s ^ (1 / 6 : ℝ) * s ^ (-(13 / 12) : ℝ) = t / s := by
        rw [ht, rj p (c := 1 / 12 - 1) (by norm_num), Real.rpow_sub p, Real.rpow_one]
      have z := Real.rpow_nonneg p.le (-(13 / 12) : ℝ)
      calc _ ≤ ∑ i ∈ Finset.range (n + 1), δ * (2 * b * U.S i ^ (-(11 / 6) : ℝ) * s ^ (-(13 / 12) : ℝ)) := norm_sum_le_of_le _ fun i hi => (f1 i (g i hi) _).trans (mul_le_mul_of_nonneg_left (two i (g i hi)) δ0)
        _ = δ * (2 * b * s ^ (-(13 / 12) : ℝ) * ∑ i ∈ Finset.range (n + 1), U.S i ^ (-(11 / 6) : ℝ)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ δ * (2 * b * s ^ (-(13 / 12) : ℝ) * (12 * U.ν * s ^ (1 / 6 : ℝ))) := by gcongr
        _ = δ * (24 * U.ν * b * (s ^ (1 / 6 : ℝ) * s ^ (-(13 / 12) : ℝ))) := by ring
        _ = _ := by rw [e1]; ring
    have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have q : ‖(β : ℂ) • U.H (x s)‖ ≤ β * (N₂ * t) := by
      rw [norm_smul, norm_real, Real.norm_of_nonneg β0]; exact mul_le_mul_of_nonneg_left (size₂ n l s hs) β0
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add m (norm_add_le _ _))) q).trans ?_)
    rw [norm_smul, norm_smul, n2]
    have k1 := k true
    have k2 := k false
    calc _ ≤ δ * (24 * U.ν * b * t / s) + (1 / 2 * (δ * (C * t / s)) + 1 / 2 * (δ * (C * t / s))) + β * (N₂ * t) := by gcongr
      _ = _ := by ring
  have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
  have bs : U.b s ≤ 1 / (U.k ^ 2 * U.S 0) / s := by
    unfold World.b
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc _ = U.k ^ 2 * (U.S 0 * s) := by ring
      _ ≤ U.k ^ 2 * (s * s) := by gcongr
      _ = _ := by ring
  have b0' := (h.b_le s0).1
  constructor
  · have e : U.T n s (x s) = ∑ i ∈ Finset.range (n + 1), U.K i s (x s) + (U.b s : ℂ) • U.H (x s) := by simp [World.T, LinearMap.sum_apply]
    rw [e]
    refine (go (fun i => U.K i s) (U.b s) 1 zero_le_one b0' (fun i hi v => by rw [one_mul]; exact h.more i s (ins i hi) v) (fun σ i hi => (h.quiet σ i s (ins i hi)).none)
      (fun σ i hi => by simpa using (h.quiet σ i s (ins i hi)).plain.one) (fun σ i hi j hj ne => h.Kp σ i j ne s s (ins i hi) (ins j hj))).trans ?_
    calc _ ≤ 1 * ((24 * U.ν * b + C) * t / s) + 1 / (U.k ^ 2 * U.S 0) / s * (N₂ * t) := by gcongr
      _ = _ := by unfold total; ring
  · have e : U.T' n s (x s) = ∑ i ∈ Finset.range (n + 1), U.K' i s (x s) - ((2 / s * U.b s : ℝ) : ℂ) • U.H (x s) := by
      simp only [World.T', World.b', LinearMap.add_apply, LinearMap.sum_apply, neg_mul, ofReal_neg, neg_smul, LinearMap.neg_apply, LinearMap.smul_apply]; abel
    have flip : ‖U.T' n s (x s)‖ = ‖∑ i ∈ Finset.range (n + 1), (-U.K' i s) (x s) + ((2 / s * U.b s : ℝ) : ℂ) • U.H (x s)‖ := by
      rw [e, ← norm_neg]; congr 1; simp only [LinearMap.neg_apply, Finset.sum_neg_distrib]; abel
    rw [flip]
    refine (go (fun i => -U.K' i s) (2 / s * U.b s) (U.r / s) (by positivity) (by positivity) (fun i hi v => by rw [LinearMap.neg_apply, norm_neg]; exact h.more' i s (ins i hi) v)
      (fun σ i hi => by rw [mul_neg, neg_mul, (h.quiet σ i s (ins i hi)).none', neg_zero])
      (fun σ i hi v => by
        have := (h.quiet σ i s (ins i hi)).plain.turn v
        rw [neg_mul, LinearMap.neg_apply, norm_neg]; simpa using this)
      (fun σ i hi j hj ne => (h.Kp' σ i j ne s s (ins i hi) (ins j hj)).neg_left)).trans ?_
    have q1 : 0 ≤ (24 * U.ν * b + C) * t / s ^ 2 := by positivity
    have q2 : 0 ≤ U.r * (N₂ / (U.k ^ 2 * U.S 0)) * t / s ^ 2 := by positivity
    calc _ ≤ U.r / s * ((24 * U.ν * b + C) * t / s) + 2 / s * (1 / (U.k ^ 2 * U.S 0) / s) * (N₂ * t) := by gcongr
      _ = U.r * ((24 * U.ν * b + C) * t / s ^ 2) + 2 * (N₂ / (U.k ^ 2 * U.S 0)) * t / s ^ 2 := by ring
      _ ≤ (U.r + 2) * ((24 * U.ν * b + C) * t / s ^ 2) + 2 * (N₂ / (U.k ^ 2 * U.S 0)) * t / s ^ 2 + U.r * (N₂ / (U.k ^ 2 * U.S 0)) * t / s ^ 2 := by linarith
      _ = _ := by unfold total; ring

#print axioms leaves
#print axioms crowd
#print axioms whole
end Circle
