import Strength

/- **Dividing a state by the position of a hand, with soft edges.** `Allwaves.compared` divides a state into histories in which a hand points in one direction. It adds up `L` steps of the hand, all with the same weight. The first and the last step have no partner. So the hand is sharp only up to `2 / √L` in the mean square. Here the weights rise from zero and fall back to zero, step by step. Then every step has a partner with nearly the same weight, and the hand is sharp up to `2 / m` with `2 m` steps. `Fewquanta` uses this to count how much light is needed. -/
namespace Softly
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds Matched Allwaves Strength ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} {n : ℕ} {c : ℕ → ℝ}

section one
variable (hn : n ≠ 0)
include hn

/-- Two different steps are told apart by all marks together. -/
theorem pick {l l' : ℕ} (hl : l < n) (hl' : l' < n) : ∑ y : Fin n, conj (conj (mark n ^ (y : ℕ)) ^ l) * conj (mark n ^ (y : ℕ)) ^ l' = if l = l' then (n : ℂ) else 0 := by
  have e : ∀ y : ℕ, conj (conj (mark n ^ y) ^ l) * conj (mark n ^ y) ^ l' = (mark n ^ l * conj (mark n ^ l')) ^ y := fun y => by
    rw [map_pow, Complex.conj_conj, ← map_pow, ← pow_mul, ← pow_mul, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm y, mul_comm y]
  rw [Finset.sum_congr rfl fun (y : Fin n) _ => e y, Fin.sum_univ_eq_sum_range fun y => (mark n ^ l * conj (mark n ^ l')) ^ y]
  split_ifs with h
  · rw [h, mark_conj]
    simp
  · refine around (fun k => h ((mark_prim hn).pow_inj hl hl' ?_)) ?_
    · calc mark n ^ l = mark n ^ l * (mark n ^ l' * conj (mark n ^ l')) := by rw [mark_conj, mul_one]
        _ = (mark n ^ l * conj (mark n ^ l')) * mark n ^ l' := by ring
        _ = mark n ^ l' := by rw [k, one_mul]
    · have p : mark n ^ n = 1 := (mark_prim hn).pow_eq_one
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm _ n, mul_comm _ n, pow_mul, pow_mul, p]
      simp

/-- What two lists of states have in common is the same before and after the marks sort them. -/
theorem sorted (f g : ℕ → V) : ∑ y : Fin n, ⟪(((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj (mark n ^ (y : ℕ)) ^ l • f l, (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj (mark n ^ (y : ℕ)) ^ l • g l⟫_ℂ = ∑ l ∈ Finset.range n, ⟪f l, g l⟫_ℂ := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have n1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have q : conj (((√n)⁻¹ : ℝ) : ℂ) * (((√n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt n0.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  have e : ∀ y : Fin n, ⟪(((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj (mark n ^ (y : ℕ)) ^ l • f l, (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj (mark n ^ (y : ℕ)) ^ l • g l⟫_ℂ = (n : ℂ)⁻¹ * ∑ l ∈ Finset.range n, ∑ l' ∈ Finset.range n, conj (conj (mark n ^ (y : ℕ)) ^ l) * conj (mark n ^ (y : ℕ)) ^ l' * ⟪f l, g l'⟫_ℂ := fun y => by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, q, sum_inner]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, Finset.sum_comm]
  have s : ∀ l ∈ Finset.range n, ∑ y : Fin n, ∑ l' ∈ Finset.range n, conj (conj (mark n ^ (y : ℕ)) ^ l) * conj (mark n ^ (y : ℕ)) ^ l' * ⟪f l, g l'⟫_ℂ = n * ⟪f l, g l⟫_ℂ := fun l hl => by
    rw [Finset.sum_comm]
    have t : ∀ l' ∈ Finset.range n, ∑ y : Fin n, conj (conj (mark n ^ (y : ℕ)) ^ l) * conj (mark n ^ (y : ℕ)) ^ l' * ⟪f l, g l'⟫_ℂ = if l = l' then (n : ℂ) * ⟪f l, g l'⟫_ℂ else 0 := fun l' hl' => by
      rw [← Finset.sum_mul, pick hn (Finset.mem_range.mp hl) (Finset.mem_range.mp hl')]
      split_ifs
      · rfl
      · rw [zero_mul]
    rw [Finset.sum_congr rfl t, Finset.sum_ite_eq, if_pos hl]
  rw [Finset.sum_congr rfl s, ← Finset.mul_sum, inv_mul_cancel_left₀ n1]

theorem sorted_sq (f : ℕ → V) : ∑ y : Fin n, ‖(((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj (mark n ^ (y : ℕ)) ^ l • f l‖ ^ 2 = ∑ l ∈ Finset.range n, ‖f l‖ ^ 2 := by
  have e := sorted hn f f
  simp only [inner_self_eq_norm_sq_to_K] at e
  exact_mod_cast e

end one

/-- What is left of a state when the hand `D` is found in the direction `w`. The steps `D ^ l` count with the weights `c l`. -/
noncomputable def part (D : V →L[ℂ] V) (n : ℕ) (c : ℕ → ℝ) (w : ℂ) : V →L[ℂ] V := (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj w ^ l • ((c l : ℂ) • D ^ l)

variable {D : V →L[ℂ] V}

theorem part_seen (X : V →L[ℂ] V) (w : ℂ) (v : V) : X (part D n c w v) = (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj w ^ l • ((c l : ℂ) • X ((D ^ l) v)) := by
  simp only [part, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum]

/-- All parts together show what the state shows after some steps, on average with the weights `c l ^ 2`. -/
theorem part_sum (hn : n ≠ 0) (X X' : V →L[ℂ] V) (v : V) : ∑ y : Fin n, ⟪X (part D n c (mark n ^ (y : ℕ)) v), X' (part D n c (mark n ^ (y : ℕ)) v)⟫_ℂ = ∑ l ∈ Finset.range n, ((c l ^ 2 : ℝ) : ℂ) * ⟪X ((D ^ l) v), X' ((D ^ l) v)⟫_ℂ := by
  simp only [part_seen]
  rw [sorted hn]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, pow_two]

theorem part_all (hn : n ≠ 0) (small : ∀ v, ‖D v‖ ≤ ‖v‖) (sum : ∑ l ∈ Finset.range n, c l ^ 2 = 1) (v : V) : ∑ y : Fin n, ‖part D n c (mark n ^ (y : ℕ)) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have e := sorted_sq hn fun l => (c l : ℂ) • (D ^ l) v
  have p : ∀ w : ℂ, part D n c w v = (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj w ^ l • ((c l : ℂ) • (D ^ l) v) := fun w => part_seen 1 w v
  simp only [p]
  rw [e, ← one_mul (‖v‖ ^ 2), ← sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Foretold.pow_small small l v) 2) (sq_nonneg _)

/-- One more step of the hand turns each part by its mark. What is wrong comes from the change of the weights from one step to the next. -/
theorem part_step (c0 : c 0 = 0) (cn : c n = 0) {w : ℂ} (hw : ‖w‖ = 1) (v : V) : D (part D n c w v) - w • part D n c w v = (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj w ^ l • (((c l - c (l + 1) : ℝ) : ℂ) • (D ^ (l + 1)) v) := by
  have ww : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have p : part D n c w v = (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj w ^ l • ((c l : ℂ) • (D ^ l) v) := part_seen 1 w v
  have shift : ∑ l ∈ Finset.range n, (w * conj w ^ l * c l) • (D ^ l) v = ∑ l ∈ Finset.range n, (w * conj w ^ (l + 1) * c (l + 1)) • (D ^ (l + 1)) v := by
    have a := Finset.sum_range_succ (fun l => (w * conj w ^ l * c l) • (D ^ l) v) n
    have b := Finset.sum_range_succ' (fun l => (w * conj w ^ l * c l) • (D ^ l) v) n
    simp only [cn, c0, Complex.ofReal_zero, mul_zero, zero_smul, add_zero] at a b
    exact a.symm.trans b
  have q : w • part D n c w v = (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, (w * conj w ^ (l + 1) * c (l + 1)) • (D ^ (l + 1)) v := by
    rw [p, smul_comm, Finset.smul_sum, ← shift]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_smul, smul_smul, mul_assoc]
  rw [q, part_seen, ← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  have d : D ((D ^ l) v) = (D ^ (l + 1)) v := by rw [pow_succ']; rfl
  have t : w * conj w ^ (l + 1) = conj w ^ l := by rw [pow_succ', ← mul_assoc, ww, one_mul]
  rw [d, t, smul_smul, smul_smul, ← sub_smul, Complex.ofReal_sub, mul_sub]

theorem part_near (hn : n ≠ 0) (small : ∀ v, ‖D v‖ ≤ ‖v‖) (c0 : c 0 = 0) (cn : c n = 0) {β : ℝ} (slow : ∑ l ∈ Finset.range n, (c l - c (l + 1)) ^ 2 ≤ β ^ 2) (v : V) : ∑ y : Fin n, ‖D (part D n c (mark n ^ (y : ℕ)) v) - mark n ^ (y : ℕ) • part D n c (mark n ^ (y : ℕ)) v‖ ^ 2 ≤ β ^ 2 * ‖v‖ ^ 2 := by
  have e := sorted_sq hn fun l => ((c l - c (l + 1) : ℝ) : ℂ) • (D ^ (l + 1)) v
  rw [Finset.sum_congr rfl fun (y : Fin n) _ => by rw [part_step c0 cn (mark_one n y) v], e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right slow (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Foretold.pow_small small (l + 1) v) 2) (sq_nonneg _)

theorem part_com {R : V →L[ℂ] V} (com : Commute R D) (w : ℂ) (v : V) : R (part D n c w v) = part D n c w (R v) := by
  have p : part D n c w (R v) = (((√n)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range n, conj w ^ l • ((c l : ℂ) • (D ^ l) (R v)) := part_seen 1 w (R v)
  rw [part_seen, p]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [← ContinuousLinearMap.mul_apply R, (com.pow_right l).eq, ContinuousLinearMap.mul_apply]

/-- **Many hands, one after the other, with soft edges.** The hands `D i` do not disturb each other and make no state longer. The weights `c` start and end at zero, their squares add up to one, and they change by at most `β` in the mean square from step to step. Then every state `Φ` is divided into finitely many states `χ j`. In each of them every hand points at a number `w j i`, up to `β` in the mean square. All together show what `Φ` shows after some steps of the hands. -/
theorem softly [DecidableEq ι] {D : ι → V →L[ℂ] V} (small : ∀ i v, ‖D i v‖ ≤ ‖v‖) (com : ∀ i j, Commute (D i) (D j)) (hn : n ≠ 0) (c0 : c 0 = 0) (cn : c n = 0) (sum : ∑ l ∈ Finset.range n, c l ^ 2 = 1) {β : ℝ} (slow : ∑ l ∈ Finset.range n, (c l - c (l + 1)) ^ 2 ≤ β ^ 2) (Φ : V) (s : Finset ι) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 ≤ ‖Φ‖ ^ 2 ∧ (∀ i ∈ s, ∑ j, ‖D i (χ j) - w j i • χ j‖ ^ 2 ≤ β ^ 2 * ‖Φ‖ ^ 2) ∧
      ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word D n s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => Φ, fun _ _ => 1, fun _ _ => by simp, by simp, fun i hi => absurd hi (Finset.notMem_empty i), fun X X' z r H => by simpa using H 1 Word.none⟩
  | insert i s hi ih =>
    obtain ⟨J, _, χ, w, w1, chance, near, seen⟩ := ih
    refine ⟨J × Fin n, inferInstance, fun x => part (D i) n c (mark n ^ (x.2 : ℕ)) (χ x.1), fun x => Function.update (w x.1) i (mark n ^ (x.2 : ℕ)), fun x k => ?_, ?_, fun k hk => ?_, fun X X' z r H => ?_⟩
    · show ‖Function.update (w x.1) i (mark n ^ (x.2 : ℕ)) k‖ = 1
      by_cases e : k = i
      · rw [e, Function.update_self]; exact mark_one n _
      · rw [Function.update_of_ne e]; exact w1 _ _
    · rw [Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun j _ => part_all hn (small i) sum (χ j)).trans chance
    · rw [Fintype.sum_prod_type]
      by_cases e : k = i
      · subst e
        simp only [Function.update_self]
        refine (Finset.sum_le_sum fun j _ => part_near hn (small k) c0 cn slow (χ j)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left chance (sq_nonneg _)
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (near k (Finset.mem_of_mem_insert_of_ne hk e))
        refine le_trans (Finset.sum_le_sum fun y _ => ?_) (part_all hn (small i) sum (D k (χ j) - w j k • χ j))
        show ‖D k (part (D i) n c (mark n ^ (y : ℕ)) (χ j)) - Function.update (w j) i (mark n ^ (y : ℕ)) k • part (D i) n c (mark n ^ (y : ℕ)) (χ j)‖ ^ 2 ≤ _
        rw [Function.update_of_ne e, part_com (com k i), map_sub, map_smul]
    · have step : ∑ x : J × Fin n, ⟪X (part (D i) n c (mark n ^ (x.2 : ℕ)) (χ x.1)), X' (part (D i) n c (mark n ^ (x.2 : ℕ)) (χ x.1))⟫_ℂ = ∑ l ∈ Finset.range n, ((c l ^ 2 : ℝ) : ℂ) * ∑ j, ⟪(X * D i ^ l) (χ j), (X' * D i ^ l) (χ j)⟫_ℂ := by
        rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => part_sum hn X X' (χ j), Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; rfl
      have each : ∀ l ∈ Finset.range n, ‖∑ j, ⟪(X * D i ^ l) (χ j), (X' * D i ^ l) (χ j)⟫_ℂ - z‖ ≤ r := fun l hl =>
        seen (X * D i ^ l) (X' * D i ^ l) z r fun Y hY => by
          have := H (D i ^ l * Y) (Word.more hi (Finset.mem_range.mp hl) hY)
          simpa only [ContinuousLinearMap.mul_apply] using this
      have e : z = ∑ l ∈ Finset.range n, ((c l ^ 2 : ℝ) : ℂ) * z := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum, Complex.ofReal_one, one_mul]
      rw [step]
      nth_rw 1 [e]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le (f := fun l => ((c l ^ 2 : ℝ) : ℂ) * ∑ j, ⟪(X * D i ^ l) (χ j), (X' * D i ^ l) (χ j)⟫_ℂ - ((c l ^ 2 : ℝ) : ℂ) * z) (n := fun l => c l ^ 2 * r) _ fun l hl => ?_).trans_eq (by rw [← Finset.sum_mul, sum, one_mul])
      beta_reduce
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (each l hl) (sq_nonneg _)

section tent
variable (m : ℕ)

/-- The weights rise from zero to the middle and fall back to zero. -/
noncomputable def tent (l : ℕ) : ℝ := min (l : ℝ) (2 * m - l)

theorem tent_start : tent m 0 = 0 := by simp [tent]

theorem tent_end : tent m (2 * m) = 0 := by simp [tent]

theorem tent_step (l : ℕ) : |tent m l - tent m (l + 1)| ≤ 1 := by
  unfold tent
  push_cast
  rw [abs_le]
  constructor <;> rcases min_cases (l : ℝ) (2 * m - l) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases min_cases ((l : ℝ) + 1) (2 * m - (l + 1)) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith

theorem squares_up (k : ℕ) : (k : ℝ) ^ 3 / 3 ≤ ∑ l ∈ Finset.range (k + 1), (l : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The squares of the weights add up to at least `m ^ 3 / 3`. -/
theorem tent_sum : (m : ℝ) ^ 3 / 3 ≤ ∑ l ∈ Finset.range (2 * m), tent m l ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · refine (squares_up m).trans ?_
    have e : ∑ l ∈ Finset.range (m + 1), (l : ℝ) ^ 2 = ∑ l ∈ Finset.range (m + 1), tent m l ^ 2 := Finset.sum_congr rfl fun l hl => by
      have : (l : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [tent, min_eq_left (by linarith)]
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _

/-- **The weights of the soft edges.** With `2 m` steps the weights change by at most `3 / m` in the mean square. -/
theorem weights (hm : m ≠ 0) : ∃ c : ℕ → ℝ, c 0 = 0 ∧ c (2 * m) = 0 ∧ ∑ l ∈ Finset.range (2 * m), c l ^ 2 = 1 ∧ ∑ l ∈ Finset.range (2 * m), (c l - c (l + 1)) ^ 2 ≤ (3 / m) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  set S := ∑ l ∈ Finset.range (2 * m), tent m l ^ 2 with hS
  have lo : (m : ℝ) ^ 3 / 3 ≤ S := tent_sum m
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) lo
  have q : ((√S)⁻¹) ^ 2 = S⁻¹ := by rw [inv_pow, Real.sq_sqrt S0.le]
  refine ⟨fun l => (√S)⁻¹ * tent m l, by simp only [tent_start, mul_zero], by simp only [tent_end, mul_zero], ?_, ?_⟩
  · simp only [mul_pow, q]
    rw [← Finset.mul_sum, ← hS, inv_mul_cancel₀ S0.ne']
  · simp only [← mul_sub, mul_pow, q]
    rw [← Finset.mul_sum]
    have up : ∑ l ∈ Finset.range (2 * m), (tent m l - tent m (l + 1)) ^ 2 ≤ 2 * m := by
      refine (Finset.sum_le_sum fun l _ => (sq_le_one_iff_abs_le_one _).mpr (tent_step m l)).trans_eq ?_
      simp
    refine (mul_le_mul_of_nonneg_left up (inv_nonneg.mpr S0.le)).trans ?_
    rw [inv_mul_le_iff₀ S0, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith

end tent

section sharp
variable [CompleteSpace V] {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {b v r : ι → V →L[ℂ] V} {ω : ι → ℝ} {η : ℝ} {s : Finset ι}

/-- **The hands of light are sharp up to `3 / m` with `2 m` steps.** With equal weights it is `2 / √L` with `L` steps. -/
theorem divides [DecidableEq ι] (h : Strong U₀ U b v r ω η s) {m : ℕ} (hm : m ≠ 0) {Φ : V} (one : ‖Φ‖ = 1) : Divides (fun i => adjoint (b i)) (2 * m) s Φ (3 / m) := by
  obtain ⟨c, c0, cn, sum, slow⟩ := weights m hm
  obtain ⟨J, i, χ, w, w1, -, near, seen⟩ := softly (D := fun i => adjoint (b i)) (fun i => Anyclocks.below (h.short i)) h.puts (by omega) c0 cn sum slow Φ s
  exact ⟨J, i, χ, w, w1, fun i hi => (near i hi).trans_eq (by rw [one, one_pow, mul_one]), seen⟩

end sharp

#print axioms pick
#print axioms sorted
#print axioms sorted_sq
#print axioms part_seen
#print axioms part_sum
#print axioms part_all
#print axioms part_step
#print axioms part_near
#print axioms part_com
#print axioms softly
#print axioms tent_start
#print axioms tent_end
#print axioms tent_step
#print axioms squares_up
#print axioms tent_sum
#print axioms weights
#print axioms divides
end Softly
