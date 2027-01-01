import Cells

/- **How much true light differs from a classical wave on one cell.** On a cell of `Cells` the interaction of matter and light is compared with the force of a classical wave whose strength belongs to the first numbers `c` of the cell. The difference is one sum over the cell, seen through the marks (`rest_sum`). So the marks together see exactly the sum of the squares of its parts (`rest_marks`). The parts are small (`strays`): inside the cell the roots of the numbers of quanta differ by at most `√(2 J)`, and at the two ends of the cell only the states at the ends count. -/
namespace Cellrest
open ContinuousLinearMap Cells
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_conj turn_zero turn_round)
open Asklight (acts)
open scoped ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The pattern before `m` in the cell, for the wave `k`. Before the first one comes the last one. -/
noncomputable def before (J : ℕ) (c : κ → ℕ) (k : κ) (m : κ →₀ ℕ) : κ →₀ ℕ := if m k = c k then m + Finsupp.single k (2 * J - 1) else m - Finsupp.single k 1

/-- The pattern after `m` in the cell, for the wave `k`. After the last one comes the first one. -/
noncomputable def after (J : ℕ) (c : κ → ℕ) (k : κ) (m : κ →₀ ℕ) : κ →₀ ℕ := if m k + 1 = c k + 2 * J then m - Finsupp.single k (2 * J - 1) else m + Finsupp.single k 1

omit [Fintype κ] in
theorem add_at (m : κ →₀ ℕ) (k j : κ) (a : ℕ) : (m + Finsupp.single k a) j = m j + if j = k then a else 0 := by
  rw [Finsupp.add_apply, Finsupp.single_apply]
  congr 1
  simp only [eq_comm]

omit [Fintype κ] in
theorem sub_at (m : κ →₀ ℕ) (k j : κ) (a : ℕ) : (m - Finsupp.single k a) j = m j - if j = k then a else 0 := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  congr 1
  simp only [eq_comm]

theorem before_mem {J : ℕ} {c : κ → ℕ} {m : κ →₀ ℕ} (k : κ) (hm : m ∈ box J c) : before J c k m ∈ box J c := by
  rw [box_mem] at hm ⊢
  intro j
  have a := hm j
  unfold before
  split_ifs with h
  · rw [add_at]
    split_ifs with e
    · subst e; omega
    · omega
  · rw [sub_at]
    split_ifs with e
    · subst e; omega
    · omega

theorem after_mem {J : ℕ} {c : κ → ℕ} {m : κ →₀ ℕ} (k : κ) (hm : m ∈ box J c) : after J c k m ∈ box J c := by
  rw [box_mem] at hm ⊢
  intro j
  have a := hm j
  unfold after
  split_ifs with h
  · rw [sub_at]
    split_ifs with e
    · subst e; omega
    · omega
  · rw [add_at]
    split_ifs with e
    · subst e; omega
    · omega

theorem after_before {J : ℕ} {c : κ → ℕ} {m : κ →₀ ℕ} (k : κ) (hm : m ∈ box J c) : after J c k (before J c k m) = m := by
  have a := box_mem.mp hm k
  ext j
  by_cases h : m k = c k
  · have e : before J c k m = m + Finsupp.single k (2 * J - 1) := if_pos h
    have f : before J c k m k + 1 = c k + 2 * J := by rw [e, add_at, if_pos rfl]; omega
    rw [after, if_pos f, e, add_tsub_cancel_right]
  · have e : before J c k m = m - Finsupp.single k 1 := if_neg h
    have f : before J c k m k + 1 ≠ c k + 2 * J := by rw [e, sub_at, if_pos rfl]; omega
    rw [after, if_neg f, e, add_at, sub_at]
    split_ifs with i
    · subst i; omega
    · omega

theorem before_after {J : ℕ} {c : κ → ℕ} {m : κ →₀ ℕ} (k : κ) (hm : m ∈ box J c) : before J c k (after J c k m) = m := by
  have a := box_mem.mp hm k
  ext j
  by_cases h : m k + 1 = c k + 2 * J
  · have e : after J c k m = m - Finsupp.single k (2 * J - 1) := if_pos h
    have f : after J c k m k = c k := by rw [e, sub_at, if_pos rfl]; omega
    rw [before, if_pos f, e, add_at, sub_at]
    split_ifs with i
    · subst i; omega
    · omega
  · have e : after J c k m = m + Finsupp.single k 1 := if_neg h
    have f : after J c k m k ≠ c k := by rw [e, add_at, if_pos rfl]; omega
    rw [before, if_neg f, e, add_tsub_cancel_right]

theorem phase_add (m : κ →₀ ℕ) (k : κ) (a : ℕ) (θ : κ → ℝ) : phase (m + Finsupp.single k a) θ = phase m θ + a * θ k := by
  rw [phase, phase]
  simp only [add_at, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simp

/-- The phase that is missed if one goes around the cell. -/
noncomputable def around (J : ℕ) (θ : κ → ℝ) (k : κ) : ℂ := turn (2 * J * θ k)

theorem phase_after {J : ℕ} {c : κ → ℕ} {n : κ →₀ ℕ} (k : κ) (hn : n ∈ box J c) (θ : κ → ℝ) : turn (θ k) * turn (phase n θ) = turn (phase (after J c k n) θ) * if after J c k n k = c k then around J θ k else 1 := by
  have a := box_mem.mp hn k
  by_cases h : n k + 1 = c k + 2 * J
  · have e : after J c k n = n - Finsupp.single k (2 * J - 1) := if_pos h
    have f : after J c k n k = c k := by rw [e, sub_at, if_pos rfl]; omega
    have g : n = after J c k n + Finsupp.single k (2 * J - 1) := by
      rw [e]
      exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))).symm
    rw [if_pos f, around]
    nth_rw 1 [g]
    rw [phase_add, ← turn_add, ← turn_add]
    congr 1
    have : ((2 * J - 1 : ℕ) : ℝ) = 2 * J - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [this]
    ring
  · have e : after J c k n = n + Finsupp.single k 1 := if_neg h
    have f : after J c k n k ≠ c k := by rw [e, add_at, if_pos rfl]; omega
    rw [if_neg f, e, phase_add, ← turn_add, mul_one]
    congr 1
    push_cast
    ring

/-- One step forward for the wave `k`, written as a step to the pattern before. -/
theorem forward {J : ℕ} (c : κ → ℕ) (k : κ) (w : (κ →₀ ℕ) → W) (θ : κ → ℝ) : turn (θ k) • ∑ n ∈ box J c, turn (phase n θ) • w n = ∑ m ∈ box J c, turn (phase m θ) • (if m k = c k then around J θ k else 1) • w (before J c k m) := by
  rw [Finset.smul_sum]
  refine Finset.sum_nbij' (after J c k) (before J c k) (fun n hn => after_mem k hn) (fun m hm => before_mem k hm) (fun n hn => before_after k hn) (fun m hm => after_before k hm) fun n hn => ?_
  rw [before_after k hn, smul_smul, smul_smul, phase_after k hn]

/-- One step back for the wave `k`, written as a step to the pattern after. -/
theorem backward {J : ℕ} (c : κ → ℕ) (k : κ) (w : (κ →₀ ℕ) → W) (θ : κ → ℝ) : turn (-θ k) • ∑ n ∈ box J c, turn (phase n θ) • w n = ∑ m ∈ box J c, turn (phase m θ) • (if m k + 1 = c k + 2 * J then conj (around J θ k) else 1) • w (after J c k m) := by
  rw [Finset.smul_sum]
  refine Finset.sum_nbij' (before J c k) (after J c k) (fun n hn => before_mem k hn) (fun m hm => after_mem k hm) (fun n hn => after_before k hn) (fun m hm => before_after k hm) fun n hn => ?_
  have p := phase_after k (before_mem k hn) θ
  rw [after_before k hn] at p
  rw [after_before k hn, smul_smul, smul_smul]
  congr 1
  have q : turn (θ k) * turn (-θ k) = 1 := by rw [← turn_add, neg_add_cancel, turn_zero]
  have r : around J θ k * conj (around J θ k) = 1 := by rw [around, turn_conj, ← turn_add, neg_add_cancel, turn_zero]
  have a := box_mem.mp hn k
  by_cases h : n k = c k
  · have g : before J c k n k + 1 = c k + 2 * J := by rw [before, if_pos h, add_at, if_pos rfl]; omega
    rw [if_pos h] at p
    rw [if_pos g]
    calc turn (-θ k) * turn (phase n θ) = turn (-θ k) * (turn (phase n θ) * around J θ k) * conj (around J θ k) := by rw [mul_assoc, mul_assoc, r, mul_one]
      _ = _ := by rw [← p, ← mul_assoc, mul_comm (turn (-θ k)), q, one_mul]
  · have g : before J c k n k + 1 ≠ c k + 2 * J := by rw [before, if_neg h, sub_at, if_pos rfl]; omega
    rw [if_neg h, mul_one] at p
    rw [if_neg g, mul_one, ← p, ← mul_assoc, mul_comm (turn (-θ k)), q, one_mul]

variable [CompleteSpace W]

/-- **The force of classical waves** with the strengths of `c k` quanta, at the angles `θ`. -/
noncomputable def force (c : κ → ℕ) (A : κ → W →L[ℂ] W) (θ : κ → ℝ) : W →L[ℂ] W := ∑ k, (√(c k : ℝ) : ℂ) • (turn (θ k) • A k + turn (-θ k) • adjoint (A k))

/-- What the interaction does to the state, seen on the cell `c` at the angles `θ`, beyond the force of the classical waves. -/
noncomputable def rest (J : ℕ) (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (θ : κ → ℝ) : W := view J c (acts A Φ) θ - force c A θ (view J c Φ θ)

/-- The part with one quantum more, for the wave `k`. -/
noncomputable def more (J : ℕ) (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (z : κ → ℂ) (k : κ) (m : κ →₀ ℕ) : W :=
  (√(m k : ℝ) : ℂ) • A k (Φ (m - Finsupp.single k 1)) - (√(c k : ℝ) : ℂ) • (if m k = c k then z k else 1) • A k (Φ (before J c k m))

/-- The part with one quantum less, for the wave `k`. -/
noncomputable def less (J : ℕ) (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (z : κ → ℂ) (k : κ) (m : κ →₀ ℕ) : W :=
  (√(m k + 1 : ℕ) : ℂ) • adjoint (A k) (Φ (m + Finsupp.single k 1)) - (√(c k : ℝ) : ℂ) • (if m k + 1 = c k + 2 * J then conj (z k) else 1) • adjoint (A k) (Φ (after J c k m))

/-- **The rest is one sum over the cell.** -/
theorem rest_sum {J : ℕ} (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (θ : κ → ℝ) : rest J c A Φ θ = ∑ m ∈ box J c, turn (phase m θ) • ∑ k, (more J c A Φ (around J θ) k m + less J c A Φ (around J θ) k m) := by
  have v : ∀ B : W →L[ℂ] W, B (view J c Φ θ) = ∑ n ∈ box J c, turn (phase n θ) • B (Φ n) := fun B => by
    rw [view, map_sum]
    exact Finset.sum_congr rfl fun n _ => map_smul _ _ _
  have f : force c A θ (view J c Φ θ) = ∑ m ∈ box J c, turn (phase m θ) • ∑ k, ((√(c k : ℝ) : ℂ) • (if m k = c k then around J θ k else 1) • A k (Φ (before J c k m)) + (√(c k : ℝ) : ℂ) • (if m k + 1 = c k + 2 * J then conj (around J θ k) else 1) • adjoint (A k) (Φ (after J c k m))) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, force, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, v, v, forward c k (fun n => A k (Φ n)), backward c k (fun n => adjoint (A k) (Φ n)), ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    module
  rw [rest, f, view, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_sub, acts, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [more, less]
  abel

/-- **All marks together see the squares of the parts of the rest**, also if all dials are turned by the same angles `x`. -/
theorem rest_marks {J : ℕ} (J0 : J ≠ 0) (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (x : κ → ℝ) : ∑ b ∈ dials κ J, ‖rest J c A Φ fun k => angle J b k + x k‖ ^ 2 = (2 * J) ^ Fintype.card κ * ∑ m ∈ box J c, ‖∑ k, (more J c A Φ (around J x) k m + less J c A Φ (around J x) k m)‖ ^ 2 := by
  rw [← all_marks J0 c _ x]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : around J (fun k => angle J b k + x k) = around J x := funext fun k => by
    have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0
    have : 2 * J * (angle J b k + x k) = 2 * J * x k + b k * (2 * Real.pi) := by rw [angle]; field_simp; ring
    rw [around, around, this, turn_add, turn_round, one_mul]
  rw [rest_sum, e]

theorem root_gap {a b d : ℕ} (le : a ≤ b) (near : b ≤ a + d) : |√(b : ℝ) - √(a : ℝ)| ≤ √(d : ℝ) := by
  have h1 : √(a : ℝ) ≤ √(b : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le)
  rw [abs_of_nonneg (by linarith), sub_le_iff_le_add, ]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h2 : (b : ℝ) ≤ a + d := by exact_mod_cast near
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a), Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d), mul_nonneg (Real.sqrt_nonneg (a : ℝ)) (Real.sqrt_nonneg (d : ℝ))]

theorem two_sq {a x y : ℝ} (h : a ≤ x + y) (a0 : 0 ≤ a) : a ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

omit [CompleteSpace W] in
/-- One part: inside the cell only the difference of the roots counts, at the first number both states count. -/
theorem more_small {J : ℕ} {c : κ → ℕ} {A : κ → W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W} {z : κ → ℂ} {k : κ} {m : κ →₀ ℕ} (hz : ‖z k‖ = 1) (hm : m ∈ box J c) :
    ‖more J c A Φ z k m‖ ^ 2 ≤ 2 * ‖A k‖ ^ 2 * (2 * J * ‖Φ (before J c k m)‖ ^ 2 + ((if m k = c k then c k * ‖Φ (m - Finsupp.single k 1)‖ ^ 2 else 0) + if m k = c k then c k * ‖Φ (before J c k m)‖ ^ 2 else 0)) := by
  have a := box_mem.mp hm k
  by_cases h : m k = c k
  · have n1 : ‖more J c A Φ z k m‖ ≤ ‖A k‖ * (√(c k : ℝ) * ‖Φ (m - Finsupp.single k 1)‖) + ‖A k‖ * (√(c k : ℝ) * ‖Φ (before J c k m)‖) := by
      rw [more, if_pos h, h]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have := mul_le_mul_of_nonneg_left ((A k).le_opNorm (Φ (m - Finsupp.single k 1))) (Real.sqrt_nonneg (c k : ℝ))
        linarith
      · rw [norm_smul, norm_smul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have := mul_le_mul_of_nonneg_left ((A k).le_opNorm (Φ (before J c k m))) (Real.sqrt_nonneg (c k : ℝ))
        linarith
    have n2 := two_sq n1 (norm_nonneg _)
    rw [if_pos h, if_pos h]
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (c k) : (0 : ℝ) ≤ c k)] at n2
    have : 0 ≤ 2 * ‖A k‖ ^ 2 * (2 * J * ‖Φ (before J c k m)‖ ^ 2) := by positivity
    linarith
  · have e : before J c k m = m - Finsupp.single k 1 := if_neg h
    have n1 : ‖more J c A Φ z k m‖ ≤ √((2 * J : ℕ) : ℝ) * (‖A k‖ * ‖Φ (before J c k m)‖) := by
      rw [more, if_neg h, one_smul, e, ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real]
      exact mul_le_mul (root_gap a.1 (by omega)) ((A k).le_opNorm _) (norm_nonneg _) (Real.sqrt_nonneg _)
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    rw [if_neg h, if_neg h, add_zero, add_zero]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at n2
    push_cast at n2
    have : 0 ≤ ‖A k‖ ^ 2 * (2 * J * ‖Φ (before J c k m)‖ ^ 2) := by positivity
    linarith

theorem less_small {J : ℕ} {c : κ → ℕ} {A : κ → W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W} {z : κ → ℂ} {k : κ} {m : κ →₀ ℕ} (hz : ‖z k‖ = 1) (hm : m ∈ box J c) :
    ‖less J c A Φ z k m‖ ^ 2 ≤ 2 * ‖A k‖ ^ 2 * (2 * J * ‖Φ (after J c k m)‖ ^ 2 + ((if m k + 1 = c k + 2 * J then (c k + 2 * J) * ‖Φ (m + Finsupp.single k 1)‖ ^ 2 else 0) + if m k + 1 = c k + 2 * J then c k * ‖Φ (after J c k m)‖ ^ 2 else 0)) := by
  have a := box_mem.mp hm k
  have sA : ‖adjoint (A k)‖ = ‖A k‖ := LinearIsometryEquiv.norm_map adjoint (A k)
  have op : ∀ w, ‖adjoint (A k) w‖ ≤ ‖A k‖ * ‖w‖ := fun w => sA ▸ (adjoint (A k)).le_opNorm w
  by_cases h : m k + 1 = c k + 2 * J
  · have n1 : ‖less J c A Φ z k m‖ ≤ ‖A k‖ * (√((c k + 2 * J : ℕ) : ℝ) * ‖Φ (m + Finsupp.single k 1)‖) + ‖A k‖ * (√(c k : ℝ) * ‖Φ (after J c k m)‖) := by
      rw [less, if_pos h, h]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have := mul_le_mul_of_nonneg_left (op (Φ (m + Finsupp.single k 1))) (Real.sqrt_nonneg ((c k + 2 * J : ℕ) : ℝ))
        linarith
      · rw [norm_smul, norm_smul, RCLike.norm_conj, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have := mul_le_mul_of_nonneg_left (op (Φ (after J c k m))) (Real.sqrt_nonneg (c k : ℝ))
        linarith
    have n2 := two_sq n1 (norm_nonneg _)
    rw [if_pos h, if_pos h]
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (c k) : (0 : ℝ) ≤ c k), Real.sq_sqrt (Nat.cast_nonneg (c k + 2 * J) : (0 : ℝ) ≤ ((c k + 2 * J : ℕ) : ℝ))] at n2
    push_cast at n2
    have : 0 ≤ 2 * ‖A k‖ ^ 2 * (2 * J * ‖Φ (after J c k m)‖ ^ 2) := by positivity
    linarith
  · have e : after J c k m = m + Finsupp.single k 1 := if_neg h
    have n1 : ‖less J c A Φ z k m‖ ≤ √((2 * J : ℕ) : ℝ) * (‖A k‖ * ‖Φ (after J c k m)‖) := by
      rw [less, if_neg h, one_smul, e, ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real]
      exact mul_le_mul (root_gap (by omega) (by omega)) (op _) (norm_nonneg _) (Real.sqrt_nonneg _)
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    rw [if_neg h, if_neg h, add_zero, add_zero]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at n2
    push_cast at n2
    have : 0 ≤ ‖A k‖ ^ 2 * (2 * J * ‖Φ (after J c k m)‖ ^ 2) := by positivity
    linarith

#print axioms add_at
#print axioms sub_at
#print axioms before_mem
#print axioms after_mem
#print axioms after_before
#print axioms before_after
#print axioms phase_add
#print axioms phase_after
#print axioms forward
#print axioms backward
#print axioms rest_sum
#print axioms rest_marks
#print axioms root_gap
#print axioms two_sq
#print axioms more_small
#print axioms less_small
end Cellrest
