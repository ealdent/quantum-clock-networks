import Matched

/- **Counting quanta sets two clocks together.** So far the two clocks were compared by asking how far one is ahead (`Matched`). Here nothing is asked of the clocks themselves. Quanta are counted, one after the other, and it is never known from which of the two clocks a quantum comes: each count does `(a + conj w • b) / √(2 N)` to the state, with one of `N` numbers `w` of size one (`click`, `Dial`). A half mirror with `L ≥ 3` settings is an example (`mirror`).

After `r` counts the two hands do the same to what is left, up to a number that the record gives, and up to `3 / r` in the mean square. This is an equation (`counted`). If quanta are missing with the chance `ε ^ 2` it holds up to `2 ε ^ 2` more (`nearly`). So nearly every record leaves good clocks (`often`), and a state that never changes is a mixture of histories that follow the law, one for each record (`time`, `histories`). The proof takes off the last count of a record and so reduces `r + 1` counts to `r` counts (`norms_succ`, `cross_succ`, `sizes_succ`, `seen_succ`). -/

namespace Counted
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds Matched ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {O : Type*} [Fintype O]

/-- **The numbers of the outcomes of one count.** Each has the size one. They add up to zero, and so do their squares. -/
structure Dial (z : O → ℂ) : Prop where
  unit : ∀ o, ‖z o‖ = 1
  mean : ∑ o, z o = 0
  square : ∑ o, z o ^ 2 = 0

/-- The numbers for a half mirror with `L` settings: the outcome is a setting `j` and one of the two ports. -/
noncomputable def mirror (L : ℕ) (o : Fin L × Bool) : ℂ := (if o.2 then 1 else -1) * mark L ^ (o.1 : ℕ)

/-- A half mirror with at least three settings, all taken with the same chance, is a `Dial`. With two settings it is not. -/
theorem mirror_dial {L : ℕ} (hL : 3 ≤ L) : Dial (mirror L) where
  unit o := by
    rcases o with ⟨j, σ⟩
    cases σ <;> simp [mirror, mark_norm]
  mean := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [mirror]
  square := by
    have e : ∀ j : Fin L, ∑ σ : Bool, mirror L (j, σ) ^ 2 = 2 * (mark L ^ 2) ^ (j : ℕ) := fun j => by
      simp only [Fintype.sum_bool, mirror, if_true, Bool.false_eq_true, if_false]
      ring
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun l => (mark L ^ 2) ^ l) L, around, mul_zero]
    · exact (mark_prim (by omega)).pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
    · rw [← pow_mul, mul_comm, pow_mul, (mark_prim (by omega)).pow_eq_one, one_pow]

/-- **One counted quantum.** What a count with the outcome of the number `w` does to the state, if there are `N` outcomes: the quantum comes from the first wave, or from the second one turned back by `w`, and it is not known from which. -/
noncomputable def click (a b : V →L[ℂ] V) (N : ℕ) (w : ℂ) : V →L[ℂ] V := (((√(2 * N))⁻¹ : ℝ) : ℂ) • (a + conj w • b)

/-- What the record `s` of `r` counted quanta leaves of a state. The last outcome of the record is applied last. -/
noncomputable def gone (a b : V →L[ℂ] V) (z : O → ℂ) : (r : ℕ) → (Fin r → O) → V →L[ℂ] V
  | 0, _ => 1
  | r + 1, s => click a b (Fintype.card O) (z (s (Fin.last r))) * gone a b z r (Fin.init s)

/-- The numbers of the outcomes in a record, added up. -/
noncomputable def tally (z : O → ℂ) {r : ℕ} (s : Fin r → O) : ℂ := ∑ i, z (s i)

/-- **What the record says about how far the second clock is ahead.** It need not have the size one. -/
noncomputable def guess (z : O → ℂ) {r : ℕ} (s : Fin r → O) : ℂ := 2 / r * tally z s

/-- The turn of size one that is nearest to the number `u`. -/
noncomputable def aim (u : ℂ) : ℂ := if u = 0 then 1 else u / ‖u‖

/-- A record with one more outcome at its end. -/
def more {r : ℕ} (s : Fin r → O) (o : O) : Fin (r + 1) → O := Fin.snoc (α := fun _ => O) s o

variable {a b : V →L[ℂ] V} {z : O → ℂ} {r : ℕ} {Φ : V}

theorem sum_more {M : Type*} [AddCommMonoid M] (F : (Fin (r + 1) → O) → M) : ∑ s, F s = ∑ s : Fin r → O, ∑ o, F (more s o) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => O) (fun p => F (more p.2 p.1)) F fun p => rfl, Fintype.sum_prod_type, Finset.sum_comm]

omit [CompleteSpace V] in
theorem gone_more (s : Fin r → O) (o : O) : gone a b z (r + 1) (more s o) = click a b (Fintype.card O) (z o) * gone a b z r s := by
  rw [gone, more, Fin.snoc_last, Fin.init_snoc]

omit [Fintype O] in
theorem tally_more (s : Fin r → O) (o : O) : tally z (more s o) = tally z s + z o := by
  simp [tally, more, Fin.sum_univ_castSucc]

theorem aim_norm (u : ℂ) : ‖aim u‖ = 1 := by
  rw [aim]
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem aim_mul (u : ℂ) : (‖u‖ : ℂ) * aim u = u := by
  rw [aim]
  split_ifs with h
  · simp [h]
  · have : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

omit [CompleteSpace V] in
theorem self_inner (x : V) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K x

omit [CompleteSpace V] in
/-- **One counted quantum, summed over its outcomes.** `A` and `B` are any two operators. -/
theorem step [Nonempty O] (hz : Dial z) (A B : V →L[ℂ] V) (χ : V) :
    ∑ o, ⟪A (click a b (Fintype.card O) (z o) χ), B (click a b (Fintype.card O) (z o) χ)⟫_ℂ = (⟪A (a χ), B (a χ)⟫_ℂ + ⟪A (b χ), B (b χ)⟫_ℂ) / 2 ∧
    ∑ o, conj (z o) * ⟪A (click a b (Fintype.card O) (z o) χ), B (click a b (Fintype.card O) (z o) χ)⟫_ℂ = ⟪A (b χ), B (a χ)⟫_ℂ / 2 := by
  have zz : ∀ o, z o * conj (z o) = 1 := fun o => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.unit]; simp
  have cm : ∑ o, conj (z o) = 0 := by rw [← map_sum, hz.mean, map_zero]
  have cs : ∑ o, conj (z o) ^ 2 = 0 := by
    rw [← map_zero (starRingEnd ℂ), ← hz.square, map_sum]
    exact Finset.sum_congr rfl fun o _ => (map_pow _ _ _).symm
  have N1 : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos (α := O)
  have N0 : (0 : ℝ) < 2 * (Fintype.card O : ℝ) := by positivity
  set c : ℝ := (√(2 * (Fintype.card O : ℝ)))⁻¹ with hc
  have cc : (c : ℂ) * c * (Fintype.card O : ℂ) = 1 / 2 := by
    have : c * c * (Fintype.card O : ℝ) = 1 / 2 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt N0.le]
      field_simp
    have h2 := congrArg Complex.ofReal this
    push_cast at h2
    exact h2
  have e : ∀ o, ⟪A (click a b (Fintype.card O) (z o) χ), B (click a b (Fintype.card O) (z o) χ)⟫_ℂ = (c : ℂ) * c * (⟪A (a χ), B (a χ)⟫_ℂ + conj (z o) * ⟪A (a χ), B (b χ)⟫_ℂ + z o * ⟪A (b χ), B (a χ)⟫_ℂ + ⟪A (b χ), B (b χ)⟫_ℂ) := fun o => by
    simp only [click, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, Complex.conj_ofReal, Complex.conj_conj]
    linear_combination (c : ℂ) * c * ⟪A (b χ), B (b χ)⟫_ℂ * zz o
  constructor
  · simp only [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, cm, hz.mean, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    linear_combination (⟪A (a χ), B (a χ)⟫_ℂ + ⟪A (b χ), B (b χ)⟫_ℂ) * cc
  · have e' : ∀ o, conj (z o) * ⟪A (click a b (Fintype.card O) (z o) χ), B (click a b (Fintype.card O) (z o) χ)⟫_ℂ = (c : ℂ) * c * (conj (z o) * ⟪A (a χ), B (a χ)⟫_ℂ + conj (z o) ^ 2 * ⟪A (a χ), B (b χ)⟫_ℂ + ⟪A (b χ), B (a χ)⟫_ℂ + conj (z o) * ⟪A (b χ), B (b χ)⟫_ℂ) := fun o => by
      rw [e]
      linear_combination (c : ℂ) * c * ⟪A (b χ), B (a χ)⟫_ℂ * zz o
    simp only [e']
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, cm, cs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination ⟪A (b χ), B (a χ)⟫_ℂ * cc

omit [CompleteSpace V] in
theorem step_norm [Nonempty O] (hz : Dial z) (χ : V) : ∑ o, ‖click a b (Fintype.card O) (z o) χ‖ ^ 2 = (‖a χ‖ ^ 2 + ‖b χ‖ ^ 2) / 2 := by
  have := (step (a := a) (b := b) hz 1 1 χ).1
  simp only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K] at this
  refine Complex.ofReal_injective ?_
  push_cast
  exact this

/-- The squared lengths of what all records of `r` quanta leave of the state `Ψ`, added up. -/
noncomputable def norms (a b : V →L[ℂ] V) (z : O → ℂ) (r : ℕ) (Ψ : V) : ℝ := ∑ s : Fin r → O, ‖gone a b z r s Ψ‖ ^ 2

/-- How the tallies of the records go with the difference of the two hands, added up. -/
noncomputable def cross (a b : V →L[ℂ] V) (z : O → ℂ) (r : ℕ) (Ψ : V) : ℝ := ∑ s : Fin r → O, (conj (tally z s) * ⟪a (gone a b z r s Ψ), b (gone a b z r s Ψ)⟫_ℂ).re

/-- The squared sizes of the tallies, each with the chance of its record, added up. -/
noncomputable def sizes (a b : V →L[ℂ] V) (z : O → ℂ) (r : ℕ) (Ψ : V) : ℝ := ∑ s : Fin r → O, ‖tally z s‖ ^ 2 * ‖gone a b z r s Ψ‖ ^ 2

/-- What a thing `B` shows after all records of `r` quanta, added up. -/
noncomputable def seen (a b : V →L[ℂ] V) (z : O → ℂ) (B : V →L[ℂ] V) (r : ℕ) (Ψ : V) : ℂ := ∑ s : Fin r → O, ⟪gone a b z r s Ψ, B (gone a b z r s Ψ)⟫_ℂ

/-- **Both hands still show something.** After up to `d` steps of the two hands, in any order, the state `Ψ` has kept at least `κ` of its squared length, and this was at most `μ`. -/
def Kept (a b : V →L[ℂ] V) (d : ℕ) (κ μ : ℝ) (Ψ : V) : Prop := ‖Ψ‖ ^ 2 ≤ μ ∧ ∀ i j, i + j ≤ d → κ ≤ ‖(a ^ i * b ^ j) Ψ‖ ^ 2

section pair
variable (h : Pair a b)
include h

theorem click_a (N : ℕ) (w : ℂ) : Commute (click a b N w) a := by
  show click a b N w * a = a * click a b N w
  rw [click, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.apart]

theorem click_b (N : ℕ) (w : ℂ) : Commute (click a b N w) b := by
  show click a b N w * b = b * click a b N w
  rw [click, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.apart]

theorem gone_a (s : Fin r → O) : Commute (gone a b z r s) a := by
  induction r with
  | zero => exact Commute.one_left a
  | succ r ih => rw [gone]; exact (click_a h _ _).mul_left (ih _)

theorem gone_b (s : Fin r → O) : Commute (gone a b z r s) b := by
  induction r with
  | zero => exact Commute.one_left b
  | succ r ih => rw [gone]; exact (click_b h _ _).mul_left (ih _)

theorem gone_at_a (s : Fin r → O) (Ψ : V) : gone a b z r s (a Ψ) = a (gone a b z r s Ψ) := by
  rw [← ContinuousLinearMap.mul_apply, (gone_a h s).eq, ContinuousLinearMap.mul_apply]

theorem gone_at_b (s : Fin r → O) (Ψ : V) : gone a b z r s (b Ψ) = b (gone a b z r s Ψ) := by
  rw [← ContinuousLinearMap.mul_apply, (gone_b h s).eq, ContinuousLinearMap.mul_apply]

theorem steps_le (i j : ℕ) (v : V) : ‖(a ^ i * b ^ j) v‖ ≤ ‖v‖ := (Foretold.pow_small h.a_le i _).trans (Foretold.pow_small h.b_le j v)

theorem steps_a (i j : ℕ) (v : V) : (a ^ i * b ^ j) (a v) = (a ^ (i + 1) * b ^ j) v := by
  rw [← ContinuousLinearMap.mul_apply, mul_assoc, ← ((show Commute a b from h.apart).pow_right j).eq, ← mul_assoc, ← pow_succ]

omit [CompleteSpace V] h in
theorem steps_b (i j : ℕ) (v : V) : (a ^ i * b ^ j) (b v) = (a ^ i * b ^ (j + 1)) v := by
  rw [← ContinuousLinearMap.mul_apply, mul_assoc, ← pow_succ]

variable {κ μ : ℝ} {d : ℕ} {Ψ : V}

omit [CompleteSpace V] h in
theorem Kept.less (k : Kept a b d κ μ Ψ) {d' : ℕ} (e : d' ≤ d) : Kept a b d' κ μ Ψ := ⟨k.1, fun i j ij => k.2 i j (ij.trans e)⟩

theorem Kept.first (k : Kept a b (d + 1) κ μ Ψ) : Kept a b d κ μ (a Ψ) :=
  ⟨(pow_le_pow_left₀ (norm_nonneg _) (h.a_le Ψ) 2).trans k.1, fun i j ij => by rw [steps_a h]; exact k.2 _ _ (by omega)⟩

theorem Kept.second (k : Kept a b (d + 1) κ μ Ψ) : Kept a b d κ μ (b Ψ) :=
  ⟨(pow_le_pow_left₀ (norm_nonneg _) (h.b_le Ψ) 2).trans k.1, fun i j ij => by rw [steps_b]; exact k.2 _ _ (by omega)⟩

theorem Kept.pow_first (m : ℕ) (k : Kept a b (d + m) κ μ Ψ) : Kept a b d κ μ ((a ^ m) Ψ) := by
  induction m generalizing Ψ with
  | zero => simpa using k
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply]
    exact ih (Kept.first h (show Kept a b (d + m + 1) κ μ Ψ from k))

theorem Kept.pow_second (m : ℕ) (k : Kept a b (d + m) κ μ Ψ) : Kept a b d κ μ ((b ^ m) Ψ) := by
  induction m generalizing Ψ with
  | zero => simpa using k
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply]
    exact ih (Kept.second h (show Kept a b (d + m + 1) κ μ Ψ from k))

/-- It is enough that the state keeps its length when both hands make `m` steps. -/
theorem kept_of_high {m : ℕ} (high : κ ≤ ‖(a ^ m * b ^ m) Φ‖ ^ 2) : Kept a b m κ (‖Φ‖ ^ 2) Φ := by
  refine ⟨le_rfl, fun i j ij => high.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)⟩
  have e : a ^ m * b ^ m = a ^ (m - i) * b ^ (m - j) * (a ^ i * b ^ j) := by
    rw [← ((show Commute a b from h.apart).pow_pow i (m - j)).mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  rw [e, ContinuousLinearMap.mul_apply]
  exact steps_le h _ _ _

theorem norms_succ [Nonempty O] (hz : Dial z) (r : ℕ) (Ψ : V) : norms a b z (r + 1) Ψ = (norms a b z r (a Ψ) + norms a b z r (b Ψ)) / 2 := by
  simp only [norms]
  rw [sum_more]
  simp only [gone_more, ContinuousLinearMap.mul_apply, step_norm hz, gone_at_a h, gone_at_b h, Finset.sum_add_distrib, ← Finset.sum_div]

theorem cross_step [Nonempty O] (hz : Dial z) (S : ℂ) (χ : V) : ∑ o, (conj (S + z o) * ⟪a (click a b (Fintype.card O) (z o) χ), b (click a b (Fintype.card O) (z o) χ)⟫_ℂ).re = ((conj S * ⟪a (a χ), b (a χ)⟫_ℂ).re + (conj S * ⟪a (b χ), b (b χ)⟫_ℂ).re) / 2 + ‖a (b χ)‖ ^ 2 / 2 := by
  have s1 := (step (a := a) (b := b) hz a b χ).1
  have s2 := (step (a := a) (b := b) hz a b χ).2
  have e : b (a χ) = a (b χ) := by rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, h.apart]
  rw [e, self_inner] at s2
  have t : ∑ o, conj (S + z o) * ⟪a (click a b (Fintype.card O) (z o) χ), b (click a b (Fintype.card O) (z o) χ)⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * (conj S * ⟪a (a χ), b (a χ)⟫_ℂ) + ((1 / 2 : ℝ) : ℂ) * (conj S * ⟪a (b χ), b (b χ)⟫_ℂ) + ((‖a (b χ)‖ ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [map_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2]
    push_cast
    ring
  rw [← Complex.re_sum, t, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

theorem cross_succ [Nonempty O] (hz : Dial z) (r : ℕ) (Ψ : V) : cross a b z (r + 1) Ψ = (cross a b z r (a Ψ) + cross a b z r (b Ψ)) / 2 + norms a b z r (a (b Ψ)) / 2 := by
  simp only [cross, norms]
  rw [sum_more]
  simp only [gone_more, tally_more, ContinuousLinearMap.mul_apply, cross_step h hz, gone_at_a h, gone_at_b h, Finset.sum_add_distrib, ← Finset.sum_div]

omit [CompleteSpace V] h in
theorem sizes_step [Nonempty O] (hz : Dial z) (S : ℂ) (χ : V) : ∑ o, ‖S + z o‖ ^ 2 * ‖click a b (Fintype.card O) (z o) χ‖ ^ 2 = ‖S‖ ^ 2 * ((‖a χ‖ ^ 2 + ‖b χ‖ ^ 2) / 2) + (‖a χ‖ ^ 2 + ‖b χ‖ ^ 2) / 2 + (conj S * ⟪a χ, b χ⟫_ℂ).re := by
  have s1 := step_norm (a := a) (b := b) hz χ
  have s2 := (step (a := a) (b := b) hz 1 1 χ).2
  simp only [ContinuousLinearMap.one_apply, self_inner] at s2
  have n : ∀ o, ‖S + z o‖ ^ 2 * ‖click a b (Fintype.card O) (z o) χ‖ ^ 2 = ‖S‖ ^ 2 * ‖click a b (Fintype.card O) (z o) χ‖ ^ 2 + ‖click a b (Fintype.card O) (z o) χ‖ ^ 2 + 2 * (S * (conj (z o) * ((‖click a b (Fintype.card O) (z o) χ‖ ^ 2 : ℝ) : ℂ))).re := fun o => by
    rw [Complex.sq_norm (S + z o), Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, hz.unit o, ← mul_assoc, Complex.re_mul_ofReal]
    ring
  simp only [n]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, s1, s2]
  have c : (S * (⟪b χ, a χ⟫_ℂ / 2)).re = (conj S * ⟪a χ, b χ⟫_ℂ).re / 2 := by
    have e : S * (⟪b χ, a χ⟫_ℂ / 2) = ((1 / 2 : ℝ) : ℂ) * conj (conj S * ⟪a χ, b χ⟫_ℂ) := by
      rw [map_mul, Complex.conj_conj, inner_conj_symm]
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, Complex.conj_re]
    ring
  rw [c]
  ring

theorem sizes_succ [Nonempty O] (hz : Dial z) (r : ℕ) (Ψ : V) : sizes a b z (r + 1) Ψ = (sizes a b z r (a Ψ) + sizes a b z r (b Ψ)) / 2 + (norms a b z r (a Ψ) + norms a b z r (b Ψ)) / 2 + cross a b z r Ψ := by
  simp only [sizes, norms, cross]
  rw [sum_more]
  simp only [gone_more, tally_more, ContinuousLinearMap.mul_apply, sizes_step hz, gone_at_a h, gone_at_b h, Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc', mul_add]

theorem seen_succ [Nonempty O] (hz : Dial z) (B : V →L[ℂ] V) (r : ℕ) (Ψ : V) : seen a b z B (r + 1) Ψ = (seen a b z B r (a Ψ) + seen a b z B r (b Ψ)) / 2 := by
  have s := fun χ => (step (a := a) (b := b) hz 1 B χ).1
  simp only [ContinuousLinearMap.one_apply] at s
  simp only [seen]
  rw [sum_more]
  simp only [gone_more, ContinuousLinearMap.mul_apply, s, gone_at_a h, gone_at_b h, Finset.sum_add_distrib, ← Finset.sum_div]

omit [CompleteSpace V] h in
theorem norms_zero (Ψ : V) : norms a b z 0 Ψ = ‖Ψ‖ ^ 2 := by simp [norms, gone]

omit [CompleteSpace V] h in
theorem cross_zero (Ψ : V) : cross a b z 0 Ψ = 0 := by simp [cross, tally]

omit [CompleteSpace V] h in
theorem sizes_zero (Ψ : V) : sizes a b z 0 Ψ = 0 := by simp [sizes, tally]

omit [CompleteSpace V] h in
theorem seen_zero (B : V →L[ℂ] V) (Ψ : V) : seen a b z B 0 Ψ = ⟪Ψ, B Ψ⟫_ℂ := by simp [seen, gone]

theorem norms_bounds [Nonempty O] (hz : Dial z) (k : Kept a b r κ μ Ψ) : κ ≤ norms a b z r Ψ ∧ norms a b z r Ψ ≤ μ := by
  induction r generalizing Ψ with
  | zero =>
    rw [norms_zero]
    exact ⟨by simpa using k.2 0 0 le_rfl, k.1⟩
  | succ r ih =>
    rw [norms_succ h hz]
    have i1 := ih (Kept.first h k)
    have i2 := ih (Kept.second h k)
    constructor <;> linarith [i1.1, i1.2, i2.1, i2.2]

theorem cross_bounds [Nonempty O] (hz : Dial z) (k : Kept a b (r + 1) κ μ Ψ) : r / 2 * κ ≤ cross a b z r Ψ ∧ cross a b z r Ψ ≤ r / 2 * μ := by
  induction r generalizing Ψ with
  | zero => rw [cross_zero]; simp
  | succ r ih =>
    rw [cross_succ h hz]
    have i1 := ih (Kept.first h k)
    have i2 := ih (Kept.second h k)
    have i3 := norms_bounds h hz (Kept.first h (Kept.second h k))
    push_cast
    constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, i3.1, i3.2]

theorem sizes_bounds [Nonempty O] (hz : Dial z) (k : Kept a b r κ μ Ψ) : κ * ((r ^ 2 + 3 * r) / 4) ≤ sizes a b z r Ψ ∧ sizes a b z r Ψ ≤ μ * ((r ^ 2 + 3 * r) / 4) := by
  induction r generalizing Ψ with
  | zero => rw [sizes_zero]; simp
  | succ r ih =>
    rw [sizes_succ h hz]
    have i1 := ih (Kept.first h k)
    have i2 := ih (Kept.second h k)
    have i3 := norms_bounds h hz (Kept.first h k)
    have i4 := norms_bounds h hz (Kept.second h k)
    have i5 := cross_bounds h hz k
    have e : ∀ c : ℝ, c * (((r + 1 : ℕ) ^ 2 + 3 * ((r + 1 : ℕ) : ℝ)) / 4) = c * ((r ^ 2 + 3 * r) / 4) + c + r / 2 * c := fun c => by
      push_cast
      ring
    rw [e, e]
    constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, i4.1, i4.2, i5.1, i5.2]

theorem seen_near [Nonempty O] (hz : Dial z) (B : V →L[ℂ] V) (x : ℂ) (η : ℝ) (near : ∀ i j, i + j = r → ‖⟪(a ^ i * b ^ j) Ψ, B ((a ^ i * b ^ j) Ψ)⟫_ℂ - x‖ ≤ η) : ‖seen a b z B r Ψ - x‖ ≤ η := by
  induction r generalizing Ψ with
  | zero => rw [seen_zero]; simpa using near 0 0 rfl
  | succ r ih =>
    rw [seen_succ h hz]
    have i1 := ih (Ψ := a Ψ) fun i j ij => by rw [steps_a h]; exact near _ _ (by omega)
    have i2 := ih (Ψ := b Ψ) fun i j ij => by rw [steps_b]; exact near _ _ (by omega)
    have e : (seen a b z B r (a Ψ) + seen a b z B r (b Ψ)) / 2 - x = ((seen a b z B r (a Ψ) - x) + (seen a b z B r (b Ψ) - x)) / 2 := by ring
    have n2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [e, norm_div, n2]
    have := norm_add_le (seen a b z B r (a Ψ) - x) (seen a b z B r (b Ψ) - x)
    linarith

omit h in
/-- An operator that shortens nothing much of one state keeps the comparison of this state with all others. -/
theorem held {C : V →L[ℂ] V} (small : ∀ v, ‖C v‖ ≤ ‖v‖) (v x : V) : ‖⟪C v, C x⟫_ℂ - ⟪v, x⟫_ℂ‖ ≤ √(‖v‖ ^ 2 - ‖C v‖ ^ 2) * ‖x‖ := by
  have n1 : ‖C‖ ≤ 1 := C.opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact small v
  have back : ‖adjoint C (C v)‖ ≤ ‖C v‖ := by
    refine ((adjoint C).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact n1
  have e : RCLike.re ⟪adjoint C (C v), v⟫_ℂ = ‖C v‖ ^ 2 := by
    rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have d : ‖adjoint C (C v) - v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖C v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), e]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) back 2]
  have q : ⟪C v, C x⟫_ℂ - ⟪v, x⟫_ℂ = ⟪adjoint C (C v) - v, x⟫_ℂ := by rw [inner_sub_left, adjoint_inner_left]
  have s := Real.sqrt_le_sqrt d
  rw [Real.sqrt_sq (norm_nonneg _)] at s
  rw [q]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right s (norm_nonneg _))

theorem seen_bound [Nonempty O] (hz : Dial z) (k : Kept a b r κ (‖Φ‖ ^ 2) Φ) {B : V →L[ℂ] V} (Ba : B * a = a * B) (Bb : B * b = b * B) : ‖seen a b z B r Φ - ⟪Φ, B Φ⟫_ℂ‖ ≤ √(‖Φ‖ ^ 2 - κ) * ‖B Φ‖ := by
  refine seen_near h hz B _ _ fun i j ij => ?_
  have c : Commute B (a ^ i * b ^ j) := ((show Commute B a from Ba).pow_right i).mul_right ((show Commute B b from Bb).pow_right j)
  rw [← ContinuousLinearMap.mul_apply B, c.eq, ContinuousLinearMap.mul_apply]
  refine (held (steps_le h i j) Φ (B Φ)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  linarith [k.2 i j ij.le]

omit [CompleteSpace V] h in
theorem apart_sq (c : ℝ) (S : ℂ) (x y : V) : ‖y - ((c : ℂ) * S) • x‖ ^ 2 = ‖y‖ ^ 2 + c ^ 2 * (‖S‖ ^ 2 * ‖x‖ ^ 2) - 2 * c * (conj S * ⟪x, y⟫_ℂ).re := by
  have t : RCLike.re ⟪y, ((c : ℂ) * S) • x⟫_ℂ = c * (conj S * ⟪x, y⟫_ℂ).re := by
    have e : ⟪y, ((c : ℂ) * S) • x⟫_ℂ = (c : ℂ) * conj (conj S * ⟪x, y⟫_ℂ) := by
      rw [inner_smul_right, map_mul, Complex.conj_conj, inner_conj_symm, mul_assoc]
    rw [e]
    exact (Complex.re_ofReal_mul _ _).trans (by rw [Complex.conj_re])
  rw [norm_sub_sq (𝕜 := ℂ), t, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

theorem off_eq (r : ℕ) (Ψ : V) : ∑ s : Fin r → O, ‖b (gone a b z r s Ψ) - guess z s • a (gone a b z r s Ψ)‖ ^ 2 = norms a b z r (b Ψ) + 4 / r ^ 2 * sizes a b z r (a Ψ) - 4 / r * cross a b z r Ψ := by
  simp only [norms, sizes, cross, gone_at_a h, gone_at_b h]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have g : guess z s = ((2 / r : ℝ) : ℂ) * tally z s := by simp [guess]
  rw [g, apart_sq]
  ring

/-- **How far the two hands are apart after the count**, summed over all records, between two bounds. -/
theorem spread [Nonempty O] (hz : Dial z) (hr : r ≠ 0) (k : Kept a b (r + 1) κ μ Ψ) : κ * (2 + 3 / r) - 2 * μ ≤ ∑ s : Fin r → O, ‖b (gone a b z r s Ψ) - guess z s • a (gone a b z r s Ψ)‖ ^ 2 ∧ ∑ s : Fin r → O, ‖b (gone a b z r s Ψ) - guess z s • a (gone a b z r s Ψ)‖ ^ 2 ≤ μ * (2 + 3 / r) - 2 * κ := by
  rw [off_eq h]
  have r0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have n := norms_bounds h hz (Kept.second h k)
  have s := sizes_bounds h hz (Kept.first h k)
  have c := cross_bounds h hz k
  have e1 : ∀ c : ℝ, 4 / (r : ℝ) ^ 2 * (c * (((r : ℝ) ^ 2 + 3 * r) / 4)) = c * (1 + 3 / r) := fun c => by field_simp
  have e2 : ∀ c : ℝ, 4 / (r : ℝ) * (r / 2 * c) = 2 * c := fun c => by
    field_simp
    ring
  have p1 : 0 ≤ 4 / (r : ℝ) ^ 2 := by positivity
  have p2 : 0 ≤ 4 / (r : ℝ) := by positivity
  have s1 := mul_le_mul_of_nonneg_left s.1 p1
  have s2 := mul_le_mul_of_nonneg_left s.2 p1
  have c1 := mul_le_mul_of_nonneg_left c.1 p2
  have c2 := mul_le_mul_of_nonneg_left c.2 p2
  rw [e1] at s1 s2
  rw [e2] at c1 c2
  constructor <;> linarith [n.1, n.2]

omit [CompleteSpace V] [Fintype O] h in
theorem turned {X Y R t D : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (RR : R ^ 2 ≤ X * Y) (t0 : 0 ≤ t) (D1 : X - Y ≤ D) (D2 : Y - X ≤ D) : Y - 2 * R + X ≤ 4 * (Y - 2 * t * R + t ^ 2 * X) + 3 * D := by
  rcases le_or_gt R 0 with R0 | R0
  · have q : (2 * R) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have q' := abs_le_of_sq_le_sq' q (by linarith)
    nlinarith [mul_nonneg t0 (neg_nonneg.mpr R0), mul_nonneg (sq_nonneg t) X0, q'.1]
  · have Xp : 0 < X := by
      rcases X0.eq_or_lt with e | e
      · rw [← e, zero_mul] at RR
        nlinarith [pow_pos R0 2]
      · exact e
    have key : 0 ≤ X * (4 * (Y - 2 * t * R + t ^ 2 * X) + 3 * D - (Y - 2 * R + X)) := by
      have sq := sq_nonneg (2 * t * X - 2 * R)
      rcases le_or_gt R X with RX | RX
      · have : R ^ 2 ≤ X * R := by nlinarith
        nlinarith [mul_nonneg Xp.le (show 0 ≤ 3 * Y - 3 * X + 3 * D by linarith), mul_nonneg Xp.le (sub_nonneg.mpr RX)]
      · have XY : X < Y := by
          have : X * X < X * Y := by nlinarith
          exact lt_of_mul_lt_mul_left this Xp.le
        nlinarith [mul_nonneg Xp.le (show 0 ≤ 2 * (Y - X) + 2 * (R - X) by linarith), mul_nonneg Xp.le (show 0 ≤ D - (Y - X) by linarith)]
    have := (mul_nonneg_iff_of_pos_left Xp).mp key
    linarith

omit [CompleteSpace V] [Fintype O] h in
/-- If the answer `u` is replaced by the turn that is nearest to it, the two hands are at most twice as far apart, up to what the hands lose. -/
theorem aimed (u : ℂ) (x y : V) {D : ℝ} (D1 : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ D) (D2 : ‖y‖ ^ 2 - ‖x‖ ^ 2 ≤ D) : ‖y - aim u • x‖ ^ 2 ≤ 4 * ‖y - u • x‖ ^ 2 + 3 * D := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = RCLike.re ⟪y, aim u • x⟫_ℂ := ⟨_, rfl⟩
  have n : ‖aim u • x‖ = ‖x‖ := by rw [norm_smul, aim_norm, one_mul]
  have e1 : ‖y - aim u • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * R + ‖x‖ ^ 2 := by rw [norm_sub_sq (𝕜 := ℂ), n, hR]
  have e2 : ‖y - u • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ‖u‖ * R + ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
    have e : u • x = ((‖u‖ : ℝ) : ℂ) • aim u • x := by rw [smul_smul, aim_mul]
    have re : RCLike.re ((‖u‖ : ℂ) * ⟪y, aim u • x⟫_ℂ) = ‖u‖ * R := by
      rw [hR]
      exact Complex.re_ofReal_mul _ _
    rw [e, norm_sub_sq (𝕜 := ℂ), inner_smul_right, re, norm_smul, n, Complex.norm_real, norm_norm, mul_pow]
    ring
  have RR : R ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have a1 : |R| ≤ ‖y‖ * ‖x‖ := by
      rw [hR]
      exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [n]))
    have := pow_le_pow_left₀ (abs_nonneg R) a1 2
    rw [sq_abs, mul_pow] at this
    linarith
  rw [e1, e2]
  have := turned (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) RR (norm_nonneg u) D1 D2
  linarith

/-- The same as `spread` with the nearest turn in place of the answer. -/
theorem spread_aim [Nonempty O] (hz : Dial z) (hr : r ≠ 0) (k : Kept a b (r + 1) κ μ Ψ) : ∑ s : Fin r → O, ‖b (gone a b z r s Ψ) - aim (guess z s) • a (gone a b z r s Ψ)‖ ^ 2 ≤ μ * (14 + 12 / r) - 14 * κ := by
  have t := (spread h hz hr k).2
  have n0 := norms_bounds h hz (k.less (Nat.le_succ r))
  have n1 := norms_bounds h hz (Kept.first h k)
  have n2 := norms_bounds h hz (Kept.second h k)
  have m : ∑ s : Fin r → O, ‖b (gone a b z r s Ψ) - aim (guess z s) • a (gone a b z r s Ψ)‖ ^ 2 ≤ ∑ s : Fin r → O, (4 * ‖b (gone a b z r s Ψ) - guess z s • a (gone a b z r s Ψ)‖ ^ 2 + 3 * (2 * ‖gone a b z r s Ψ‖ ^ 2 - ‖a (gone a b z r s Ψ)‖ ^ 2 - ‖b (gone a b z r s Ψ)‖ ^ 2)) := Finset.sum_le_sum fun s _ => by
    have la := pow_le_pow_left₀ (norm_nonneg _) (h.a_le (gone a b z r s Ψ)) 2
    have lb := pow_le_pow_left₀ (norm_nonneg _) (h.b_le (gone a b z r s Ψ)) 2
    exact aimed _ _ _ (by linarith) (by linarith)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at m
  simp only [norms, gone_at_a h, gone_at_b h] at n0 n1 n2
  have e : (12 : ℝ) / r = 4 * (3 / r) := by ring
  rw [e]
  linarith [n0.2, n1.1, n2.1]

end pair

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {ω : ℝ}

theorem click_turn (h : Two U a b ω) (N : ℕ) (w : ℂ) (t : ℝ) (v : V) : click a b N w (U t v) = turn (ω * t) • U t (click a b N w v) := by
  simp only [click, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, h.first, h.second, map_smul, map_add, smul_add]
  rw [smul_comm (turn (ω * t)), smul_comm (turn (ω * t)), smul_comm (turn (ω * t))]

theorem gone_turn (h : Two U a b ω) (s : Fin r → O) (t : ℝ) (v : V) : gone a b z r s (U t v) = turn (ω * t) ^ r • U t (gone a b z r s v) := by
  induction r generalizing v with
  | zero => simp [gone]
  | succ r ih => rw [gone, ContinuousLinearMap.mul_apply, ih, map_smul, click_turn h, smul_smul, ← pow_succ, ContinuousLinearMap.mul_apply]

/-- **After the count the state still never changes.** The law turns both hands at one rate, so it turns what every record leaves only by a number. -/
theorem rests (h : Two U a b ω) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (s : Fin r → O) (t : ℝ) : ∃ p : ℂ, U t (gone a b z r s Φ) = p • gone a b z r s Φ := by
  obtain ⟨p, hp⟩ := rest t
  have uu : conj (turn (ω * t)) * turn (ω * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  have e := gone_turn (z := z) h s t Φ
  rw [hp, map_smul] at e
  refine ⟨conj (turn (ω * t)) ^ r * p, ?_⟩
  rw [mul_smul, e, smul_smul, ← mul_pow, uu, one_pow, one_smul]

/-- **Counting quanta behind a half mirror sets two clocks together. The exact statement.**

Assumed: the hands `a` and `b` shorten no state, `a * b = b * a` and `adjoint a * b = b * adjoint a` (`Pair`). The numbers `z o`, one for each outcome `o` of one count, have the size one, and they and their squares add up to zero (`Dial`). The number `r` of counted quanta is not zero. The state `Φ` keeps its length when each hand makes `r + 1` steps.

One count with the outcome `o` does `(a + conj (z o) • b) / √(2 N)` to the state, where `N` is the number of outcomes. A record `s` is the list of the `r` outcomes, and `gone a b z r s Φ` is what it leaves.

Then:
* The chances of all records add up to the squared length of `Φ`.
* The second hand does to what is left the same as the first hand times the number `guess z s = (2 / r) * (z (s 0) + ⋯)`, up to `3 / r` in the mean square. This is an equation.
* With the turn `aim (guess z s)` of size one in place of that number, the same holds up to `12 / r`.
* Everything that commutes with both hands shows the same before the count and on average after it. -/
theorem counted [Nonempty O] (h : Pair a b) (hz : Dial z) (hr : r ≠ 0) (full : ‖(a ^ (r + 1) * b ^ (r + 1)) Φ‖ = ‖Φ‖) :
    ∑ s : Fin r → O, ‖gone a b z r s Φ‖ ^ 2 = ‖Φ‖ ^ 2 ∧
    ∑ s : Fin r → O, ‖b (gone a b z r s Φ) - guess z s • a (gone a b z r s Φ)‖ ^ 2 = 3 / r * ‖Φ‖ ^ 2 ∧
    ∑ s : Fin r → O, ‖b (gone a b z r s Φ) - aim (guess z s) • a (gone a b z r s Φ)‖ ^ 2 ≤ 12 / r * ‖Φ‖ ^ 2 ∧
    ∀ B : V →L[ℂ] V, B * a = a * B → B * b = b * B → ∑ s : Fin r → O, ⟪gone a b z r s Φ, B (gone a b z r s Φ)⟫_ℂ = ⟪Φ, B Φ⟫_ℂ := by
  have k : Kept a b (r + 1) (‖Φ‖ ^ 2) (‖Φ‖ ^ 2) Φ := kept_of_high h (by rw [full])
  have n := norms_bounds (z := z) h hz (k.less (Nat.le_succ r))
  have sp := spread h hz hr k
  have sa := spread_aim h hz hr k
  refine ⟨le_antisymm n.2 n.1, le_antisymm (by linarith [sp.2]) (by linarith [sp.1]), by linarith, fun B Ba Bb => ?_⟩
  have := seen_bound h hz (k.less (Nat.le_succ r)) Ba Bb
  rw [sub_self, Real.sqrt_zero, zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- **The same if quanta are missing with a small chance.**

Assumed as in `counted`, but the state `Φ` has the length one, and when each hand makes `r + 1` steps it keeps its squared length only up to `ε ^ 2`. In a field `ε ^ 2` is the chance that one of the two waves has fewer than `r + 1` quanta.

Then:
* The chances of all records add up to at least `1 - ε ^ 2` and at most one.
* The mean square by which the second hand differs from `guess z s` times the first hand is between `3 / r - (2 + 3 / r) ε ^ 2` and `3 / r + 2 ε ^ 2`.
* With the turn `aim (guess z s)` of size one it is at most `12 / r + 14 ε ^ 2`.
* Everything that commutes with both hands shows the same before the count and on average after it, up to `ε` times its size. -/
theorem nearly [Nonempty O] (h : Pair a b) (hz : Dial z) (hr : r ≠ 0) (one : ‖Φ‖ = 1) {ε : ℝ} (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(a ^ (r + 1) * b ^ (r + 1)) Φ‖ ^ 2) :
    (1 - ε ^ 2 ≤ ∑ s : Fin r → O, ‖gone a b z r s Φ‖ ^ 2 ∧ ∑ s : Fin r → O, ‖gone a b z r s Φ‖ ^ 2 ≤ 1) ∧
    (3 / r - (2 + 3 / r) * ε ^ 2 ≤ ∑ s : Fin r → O, ‖b (gone a b z r s Φ) - guess z s • a (gone a b z r s Φ)‖ ^ 2 ∧ ∑ s : Fin r → O, ‖b (gone a b z r s Φ) - guess z s • a (gone a b z r s Φ)‖ ^ 2 ≤ 3 / r + 2 * ε ^ 2) ∧
    ∑ s : Fin r → O, ‖b (gone a b z r s Φ) - aim (guess z s) • a (gone a b z r s Φ)‖ ^ 2 ≤ 12 / r + 14 * ε ^ 2 ∧
    ∀ B : V →L[ℂ] V, B * a = a * B → B * b = b * B → ‖∑ s : Fin r → O, ⟪gone a b z r s Φ, B (gone a b z r s Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ ε * ‖B‖ := by
  have k0 := kept_of_high h high
  have k : Kept a b (r + 1) (1 - ε ^ 2) 1 Φ := by rwa [one, one_pow] at k0
  have n := norms_bounds (z := z) h hz (k.less (Nat.le_succ r))
  have sp := spread h hz hr k
  have sa := spread_aim h hz hr k
  refine ⟨n, ⟨by linarith [sp.1], by linarith [sp.2]⟩, by linarith, fun B Ba Bb => ?_⟩
  have := seen_bound h hz (k0.less (Nat.le_succ r)) Ba Bb
  rw [one, one_pow, sub_sub_cancel, Real.sqrt_sq e0] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ e0)
  have := B.le_opNorm Φ
  rwa [one, mul_one] at this

theorem high_le (h : Pair a b) {m n : ℕ} (mn : m ≤ n) (Ψ : V) : ‖(a ^ n * b ^ n) Ψ‖ ≤ ‖(a ^ m * b ^ m) Ψ‖ := by
  have e : a ^ n * b ^ n = a ^ (n - m) * b ^ (n - m) * (a ^ m * b ^ m) := by
    rw [← ((show Commute a b from h.apart).pow_pow m (n - m)).mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel mn]
  rw [e, ContinuousLinearMap.mul_apply]
  exact steps_le h _ _ _

variable {K : ℕ} {δ ε ε' : ℝ} {w : ℂ}

/-- A state brought back to the length one. -/
noncomputable def whole (χ : V) : V := ((‖χ‖⁻¹ : ℝ) : ℂ) • χ

/-- **Two clocks that have been set together are a crowd.** This is `Matched.Two.crowd` for any state `χ` that never changes and is `Good`. -/
theorem crowd (h : Two U a b ω) {χ : V} (rest : ∀ t, ∃ p : ℂ, U t χ = p • χ) (hw : ‖w‖ = 1) (e0 : 0 ≤ ε) (good : Good a b w K δ ε χ) : Crowd U (both a b w) (whole χ) K ω δ ε := by
  have ww : conj w * w = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have cw : ‖conj w‖ = 1 := by rw [RCLike.norm_conj, hw]
  have x0 : 0 < ‖χ‖ := norm_pos_iff.mpr good.some
  have n : ∀ C : V →L[ℂ] V, ‖C (whole χ)‖ = ‖χ‖⁻¹ * ‖C χ‖ := fun C => by
    rw [whole, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
  have sq : ∀ C : V →L[ℂ] V, (1 - ε ^ 2) * ‖χ‖ ^ 2 ≤ ‖C χ‖ ^ 2 → 1 - ε ^ 2 ≤ ‖C (whole χ)‖ ^ 2 := fun C hC => by
    rw [n, mul_pow, inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
    exact hC
  have d : ‖a (whole χ) - conj w • b (whole χ)‖ ≤ δ := by
    have e : a - conj w • b = -(conj w • (b - w • a)) := by rw [smul_sub, smul_smul, ww, one_smul, neg_sub]
    have := n (a - conj w • b)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply] at this
    rw [this, e, ContinuousLinearMap.neg_apply, norm_neg, ContinuousLinearMap.smul_apply, norm_smul, cw, one_mul, inv_mul_le_iff₀ x0, mul_comm]
    exact good.close
  refine ⟨⟨?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, e0⟩, fun t => ?_, fun t i v => ?_, h.runs⟩
  · have := n 1
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inv_mul_cancel₀ x0.ne'] at this
    exact this
  · cases i
    · exact h.short
    · simp only [both, if_true]
      rw [norm_smul, cw, one_mul]
      exact h.small
  · cases i <;> cases j <;> simp [both, h.apart]
  · have d0 : 0 ≤ δ := (norm_nonneg _).trans d
    cases i <;> cases j
    · simpa [both] using d0
    · simpa [both] using d
    · rw [norm_sub_rev]; simpa [both] using d
    · simpa [both] using d0
  · cases i
    · simpa [both] using sq _ good.first
    · simp only [both, if_true]
      rw [smul_pow, ContinuousLinearMap.smul_apply, norm_smul, norm_pow, cw, one_pow, one_mul]
      exact sq _ good.second
  · obtain ⟨p, hp⟩ := rest t
    exact ⟨p, by rw [whole, map_smul, hp, smul_comm]⟩
  · cases i
    · simpa [both] using h.first t v
    · simp only [both, if_true, ContinuousLinearMap.smul_apply]
      rw [h.second, map_smul, smul_comm]

open Classical in
/-- A state is `Good`, or it is far apart, or one of the hands loses much of it. -/
theorem good_or (h : Pair a b) (w : ℂ) (K : ℕ) (d0 : 0 < δ) (e0 : 0 < ε') (χ : V) : ‖χ‖ ^ 2 - ‖b χ - w • a χ‖ ^ 2 / δ ^ 2 - (‖χ‖ ^ 2 - ‖(a ^ (K - 1)) χ‖ ^ 2) / ε' ^ 2 - (‖χ‖ ^ 2 - ‖(b ^ (K - 1)) χ‖ ^ 2) / ε' ^ 2 ≤ if Good a b w K δ ε' χ then ‖χ‖ ^ 2 else 0 := by
  have ale : ‖(a ^ (K - 1)) χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Foretold.pow_small h.a_le _ _) 2
  have ble : ‖(b ^ (K - 1)) χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Foretold.pow_small h.b_le _ _) 2
  have p1 : 0 ≤ ‖b χ - w • a χ‖ ^ 2 / δ ^ 2 := by positivity
  have p2 : 0 ≤ (‖χ‖ ^ 2 - ‖(a ^ (K - 1)) χ‖ ^ 2) / ε' ^ 2 := div_nonneg (sub_nonneg.mpr ale) (by positivity)
  have p3 : 0 ≤ (‖χ‖ ^ 2 - ‖(b ^ (K - 1)) χ‖ ^ 2) / ε' ^ 2 := div_nonneg (sub_nonneg.mpr ble) (by positivity)
  split_ifs with g
  · linarith
  · by_cases c0 : χ = 0
    · have : ‖χ‖ ^ 2 = 0 := by rw [c0, norm_zero]; norm_num
      linarith
    by_cases c1 : ‖b χ - w • a χ‖ ≤ δ * ‖χ‖
    · by_cases c2 : (1 - ε' ^ 2) * ‖χ‖ ^ 2 ≤ ‖(a ^ (K - 1)) χ‖ ^ 2
      · have c3 : ¬ (1 - ε' ^ 2) * ‖χ‖ ^ 2 ≤ ‖(b ^ (K - 1)) χ‖ ^ 2 := fun c3 => g ⟨c0, c1, c2, c3⟩
        have : ‖χ‖ ^ 2 ≤ (‖χ‖ ^ 2 - ‖(b ^ (K - 1)) χ‖ ^ 2) / ε' ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          push_neg at c3
          linarith
        linarith
      · have : ‖χ‖ ^ 2 ≤ (‖χ‖ ^ 2 - ‖(a ^ (K - 1)) χ‖ ^ 2) / ε' ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          push_neg at c2
          linarith
        linarith
    · have : ‖χ‖ ^ 2 ≤ ‖b χ - w • a χ‖ ^ 2 / δ ^ 2 := by
        push_neg at c1
        have s : (δ * ‖χ‖) ^ 2 ≤ ‖b χ - w • a χ‖ ^ 2 := by gcongr
        rw [le_div_iff₀ (by positivity)]
        rw [mul_pow] at s
        linarith
      linarith

open Classical in
/-- **Nearly every record leaves good clocks.** The chance of all records after which the two hands agree up to `δ`, once the second is set back by the turn `aim (guess z s)`, and after which both hands can still make `K - 1` steps, is nearly one, if the counted quanta `r` are many.

Assumed: `Pair`, `Dial`, the state has the length one, and when each hand makes `r + K` steps it keeps its squared length up to `ε ^ 2`. -/
theorem often [Nonempty O] (h : Pair a b) (hz : Dial z) (one : ‖Φ‖ = 1) (hr : r ≠ 0) (hK : K ≠ 0) (d0 : 0 < δ) (e0 : 0 < ε') (high : 1 - ε ^ 2 ≤ ‖(a ^ (r + K) * b ^ (r + K)) Φ‖ ^ 2) :
    1 - ε ^ 2 - (12 / r + 14 * ε ^ 2) / δ ^ 2 - 2 * ε ^ 2 / ε' ^ 2 ≤ ∑ s : Fin r → O, if Good a b (aim (guess z s)) K δ ε' (gone a b z r s Φ) then ‖gone a b z r s Φ‖ ^ 2 else 0 := by
  have k0 := kept_of_high h high
  rw [one, one_pow] at k0
  have x1 := norms_bounds (z := z) h hz (k0.less (Nat.le_add_right r K))
  have ka : Kept a b r (1 - ε ^ 2) 1 ((a ^ (K - 1)) Φ) := Kept.pow_first h (K - 1) (k0.less (by omega))
  have kb : Kept a b r (1 - ε ^ 2) 1 ((b ^ (K - 1)) Φ) := Kept.pow_second h (K - 1) (k0.less (by omega))
  have xa := (norms_bounds (z := z) h hz ka).1
  have xb := (norms_bounds (z := z) h hz kb).1
  have xd := spread_aim h hz hr (k0.less (by omega))
  have ca : ∀ s : Fin r → O, gone a b z r s ((a ^ (K - 1)) Φ) = (a ^ (K - 1)) (gone a b z r s Φ) := fun s => by
    rw [← ContinuousLinearMap.mul_apply, ((gone_a h s).pow_right (K - 1)).eq, ContinuousLinearMap.mul_apply]
  have cb : ∀ s : Fin r → O, gone a b z r s ((b ^ (K - 1)) Φ) = (b ^ (K - 1)) (gone a b z r s Φ) := fun s => by
    rw [← ContinuousLinearMap.mul_apply, ((gone_b h s).pow_right (K - 1)).eq, ContinuousLinearMap.mul_apply]
  simp only [norms, ca, cb] at x1 xa xb
  refine le_trans ?_ (Finset.sum_le_sum fun s _ => good_or h (aim (guess z s)) K d0 e0 (gone a b z r s Φ))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  have e4 := div_le_div_of_nonneg_right (xd.trans_eq (show (1 : ℝ) * (14 + 12 / r) - 14 * (1 - ε ^ 2) = 12 / r + 14 * ε ^ 2 by ring)) (sq_nonneg δ)
  have ea := div_le_div_of_nonneg_right ((sub_le_sub x1.2 xa).trans_eq (show (1 : ℝ) - (1 - ε ^ 2) = ε ^ 2 by ring)) (sq_nonneg ε')
  have eb := div_le_div_of_nonneg_right ((sub_le_sub x1.2 xb).trans_eq (show (1 : ℝ) - (1 - ε ^ 2) = ε ^ 2 by ring)) (sq_nonneg ε')
  have es : 2 * ε ^ 2 / ε' ^ 2 = ε ^ 2 / ε' ^ 2 + ε ^ 2 / ε' ^ 2 := by ring
  rw [es]
  linarith [x1.1]

open Classical in
/-- What one record adds to the mixture, against what a thing `B` shows after this record. -/
theorem each_record (h : Two U a b ω) {T : ℝ} [Fact (0 < T)] {χ : V} (rest : ∀ t, ∃ p : ℂ, U t χ = p • χ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hw : ‖w‖ = 1) (d0 : 0 < δ) (e1 : 0 < ε') (fits : (K - 1) * δ + ε' ≤ 1 / 2) {B : V →L[ℂ] V} (alone : B * b = b * B) :
    ‖(if Good a b w K δ ε' χ then ((‖χ‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b w) (whole χ) K ω) 1 (fun _ => B) else 0) - ⟪χ, B χ⟫_ℂ‖ ≤ (4 * ((K - 1) * δ + ε') * ‖χ‖ ^ 2 + (‖χ‖ ^ 2 - if Good a b w K δ ε' χ then ‖χ‖ ^ 2 else 0)) * ‖B‖ := by
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have f0 : 0 ≤ 4 * (((K : ℝ) - 1) * δ + ε') := by
    have : 0 ≤ ((K : ℝ) - 1) * δ := mul_nonneg (by linarith) d0.le
    linarith
  by_cases g : Good a b w K δ ε' χ
  · have hist := ((crowd h rest hw e1.le g).history (T := T) round hK fits).2.2 true B (by
      simp only [both, if_true]
      rw [mul_smul_comm, alone, smul_mul_assoc])
    have x0 : ‖χ‖ ≠ 0 := norm_ne_zero_iff.mpr g.some
    have e : ⟪χ, B χ⟫_ℂ = ((‖χ‖ ^ 2 : ℝ) : ℂ) * ⟪whole χ, B (whole χ)⟫_ℂ := by
      have y0 : ((‖χ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast x0
      rw [whole, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp
    simp only [if_pos g]
    rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), sub_self, add_zero, mul_comm (4 * (((K : ℝ) - 1) * δ + ε')), mul_assoc]
    exact mul_le_mul_of_nonneg_left hist (sq_nonneg _)
  · simp only [if_neg g]
    rw [zero_sub, norm_neg, sub_zero]
    have i : ‖⟪χ, B χ⟫_ℂ‖ ≤ ‖χ‖ ^ 2 * ‖B‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [B.le_opNorm χ, norm_nonneg χ]
    refine i.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith [sq_nonneg ‖χ‖]

open Classical in
/-- **A state that never changes is, after the count, a mixture of histories.** Count `r` quanta. For every record that is `Good`, and nearly all are (`often`), what is left is a history `told` with the law, in which both clocks show the time (`crowd`, `Unfolds.Crowd.history`). Everything that commutes with both hands sees the first state `Φ` as the mixture of these histories: it shows in `Φ` the average over the records and over all times. The error goes to zero if the counted quanta `r` are many, the wanted errors `δ` and `ε'` are small, and no quanta are missing (`ε = 0`). -/
theorem time [Nonempty O] (h : Two U a b ω) (hz : Dial z) {T : ℝ} [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hr : r ≠ 0) (d0 : 0 < δ) (e0 : 0 ≤ ε) (e1 : 0 < ε') (fits : (K - 1) * δ + ε' ≤ 1 / 2) (high : 1 - ε ^ 2 ≤ ‖(a ^ (r + K) * b ^ (r + K)) Φ‖ ^ 2) {B : V →L[ℂ] V} (Ba : B * a = a * B) (Bb : B * b = b * B) :
    ‖(∑ s : Fin r → O, if Good a b (aim (guess z s)) K δ ε' (gone a b z r s Φ) then ((‖gone a b z r s Φ‖ ^ 2 : ℝ) : ℂ) * given T (told (both a b (aim (guess z s))) (whole (gone a b z r s Φ)) K ω) 1 (fun _ => B) else 0) - ⟪Φ, B Φ⟫_ℂ‖ ≤ (ε + ε ^ 2 + (12 / r + 14 * ε ^ 2) / δ ^ 2 + 2 * ε ^ 2 / ε' ^ 2 + 4 * ((K - 1) * δ + ε')) * ‖B‖ := by
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have f0 : 0 ≤ 4 * (((K : ℝ) - 1) * δ + ε') := by
    have : 0 ≤ ((K : ℝ) - 1) * δ := mul_nonneg (by linarith) d0.le
    linarith
  have oft := often (z := z) h.toPair hz one hr hK d0 e1 high
  have high' : 1 - ε ^ 2 ≤ ‖(a ^ (r + 1) * b ^ (r + 1)) Φ‖ ^ 2 := high.trans (pow_le_pow_left₀ (norm_nonneg _) (high_le h.toPair (by omega) Φ) 2)
  have N := nearly (z := z) h.toPair hz hr one e0 high'
  have unseen := N.2.2.2 B Ba Bb
  have all := N.1.2
  have s : ∀ (G H : (Fin r → O) → ℂ) (c : ℂ), ∑ s, G s - c = ∑ s, (G s - H s) + (∑ s, H s - c) := fun G H c => by rw [Finset.sum_sub_distrib]; ring
  rw [s _ (fun s => ⟪gone a b z r s Φ, B (gone a b z r s Φ)⟫_ℂ)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ fun s _ => each_record h (rests h rest s) round hK (aim_norm _) d0 e1 fits Bb) unseen).trans ?_)
  rw [← Finset.sum_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have fx := mul_le_of_le_one_right f0 all
  linarith

/-- **`Φ` is a mixture of histories with `K` moments, up to `x`.** There is one history `ψ k` for each record `k` in `R`, with a weight `p k` and a turn `w k` of size one. The weights add up to one, up to `3 x`. In each history that has a weight:

* The state at a later time is what the law `U` makes of the state at the earlier time.
* Both clocks show the time, up to `5 / √K`, once the second one is set back by the turn `w k`.

For everything that commutes with both hands, `Φ` shows the average over these histories and over all times, up to `11 x`. This is `Matched.Mixture` with any finite set of records in place of the `L` marks, and for the things that commute with both hands. -/
def Blend (U : ℝ → V ≃ₗᵢ[ℂ] V) (a b : V →L[ℂ] V) (T : ℝ) [Fact (0 < T)] (ω : ℝ) (Φ : V) (K : ℕ) (R : Type*) [Fintype R] (x : ℝ) : Prop :=
  ∃ (p : R → ℝ) (w : R → ℂ) (ψ : R → ℝ → V), (∀ k, 0 ≤ p k ∧ ‖w k‖ = 1) ∧ 1 - 3 * x ≤ ∑ k, p k ∧ ∑ k, p k ≤ 1 ∧
    (∀ k, p k ≠ 0 → (∀ s t, ∃ q : ℂ, ‖q‖ = 1 ∧ ψ k (t + s) = q • U s (ψ k t)) ∧ Clock (fun _ => a) (ψ k) T ω (5 / √K) ∧ Clock (fun _ => conj (w k) • b) (ψ k) T ω (5 / √K)) ∧
    ∀ B : V →L[ℂ] V, B * a = a * B → B * b = b * B → ‖∑ k, (p k : ℂ) * given T (ψ k) 1 (fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 11 * x * ‖B‖

omit [CompleteSpace V] [Fintype O] in
/-- The arithmetic of `histories`. -/
theorem budget (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ r) :
    ((K : ℝ) - 1) * (x / K) + x ≤ 1 / 2 ∧ (x ^ 2 / (8 * K)) ^ 2 = x ^ 4 / (64 * K ^ 2) ∧
    (x ^ 2 / (8 * K)) ^ 2 + (12 / r + 14 * (x ^ 2 / (8 * K)) ^ 2) / (x / K) ^ 2 + 2 * (x ^ 2 / (8 * K)) ^ 2 / x ^ 2 ≤ 3 * x ∧
    x ^ 2 / (8 * K) + (x ^ 2 / (8 * K)) ^ 2 + (12 / r + 14 * (x ^ 2 / (8 * K)) ^ 2) / (x / K) ^ 2 + 2 * (x ^ 2 / (8 * K)) ^ 2 / x ^ 2 + 4 * (((K : ℝ) - 1) * (x / K) + x) ≤ 11 * x := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) many
  have e2 : (x ^ 2 / (8 * K)) ^ 2 = x ^ 4 / (64 * K ^ 2) := by ring
  have g1 : ((K : ℝ) - 1) * (x / K) ≤ x := by
    rw [mul_div_assoc', div_le_iff₀ K0]
    nlinarith
  have many' : 5 * (K : ℝ) ^ 2 ≤ r * x ^ 3 := by rwa [div_le_iff₀ (by positivity)] at many
  have x2 : x ^ 2 ≤ x / 4 := by nlinarith
  have x3 : x ^ 3 ≤ x ^ 2 / 4 := by nlinarith [sq_nonneg x]
  have x4 : x ^ 4 ≤ x ^ 3 / 4 := by nlinarith [pow_pos x0 3]
  have q4 : x ^ 4 / (64 * (K : ℝ) ^ 2) ≤ x ^ 4 / 64 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have E1 : x ^ 2 / (8 * K) ≤ x / 32 := by
    have : x ^ 2 / (8 * (K : ℝ)) ≤ x ^ 2 / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have E2 : (x ^ 2 / (8 * K)) ^ 2 ≤ x / 64 := by rw [e2]; linarith
  have t1 : 12 / (r : ℝ) / (x / K) ^ 2 ≤ 12 / 5 * x := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 12 / 5 * x * (r * (x / K) ^ 2) = 12 / 5 * (r * x ^ 3) / K ^ 2 := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (K : ℝ)]
  have t2 : 14 * (x ^ 2 / (8 * K)) ^ 2 / (x / K) ^ 2 = 14 / 64 * x ^ 2 := by
    rw [e2]
    field_simp
  have g2 : (12 / r + 14 * (x ^ 2 / (8 * K)) ^ 2) / (x / K) ^ 2 ≤ 5 / 2 * x := by
    rw [add_div, t2]
    linarith
  have g3 : 2 * (x ^ 2 / (8 * K)) ^ 2 / x ^ 2 ≤ x / 128 := by
    rw [e2, div_le_iff₀ (by positivity)]
    have : x / 128 * x ^ 2 = x ^ 3 / 128 := by ring
    rw [this]
    linarith
  exact ⟨by linarith, e2, by linarith, by linarith⟩

/-- **What one good record leaves is a history.** It has the law, and both clocks show the time in it up to `5 / √K`, once the second is set back by `w`. -/
theorem one_history (h : Two U a b ω) {T : ℝ} [Fact (0 < T)] {χ : V} (rest : ∀ t, ∃ p : ℂ, U t χ = p • χ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) (hw : ‖w‖ = 1) {x : ℝ} (x0 : 0 < x) (fits : ((K : ℝ) - 1) * (x / K) + x ≤ 1 / 2) (g : Good a b w K (x / K) x χ) :
    (∀ s t, ∃ q : ℂ, ‖q‖ = 1 ∧ told (both a b w) (whole χ) K ω (t + s) = q • U s (told (both a b w) (whole χ) K ω t)) ∧ Clock (fun _ => a) (told (both a b w) (whole χ) K ω) T ω (5 / √K) ∧ Clock (fun _ => conj w • b) (told (both a b w) (whole χ) K ω) T ω (5 / √K) := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have x1 : x ≤ 1 / 2 := by
    have : 0 ≤ ((K : ℝ) - 1) * (x / K) := mul_nonneg (by linarith) (by positivity)
    linarith
  obtain ⟨law, clock, -⟩ := (crowd h rest hw x0.le g).history (T := T) round hK fits
  have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr K0
  have small : 2 * (√(K : ℝ) * (x / K) + 2 / √K) ≤ 5 / √K := by
    have : √(K : ℝ) * (x / K) = x / √K := by
      rw [mul_div_assoc', div_eq_div_iff K0.ne' s0.ne', mul_right_comm, Real.mul_self_sqrt K0.le]
      ring
    rw [this, ← add_div, mul_div_assoc']
    gcongr
    linarith
  have c : ∀ i, Clock (fun _ => both a b w i) (told (both a b w) (whole χ) K ω) T ω (5 / √K) := fun i =>
    ⟨(clock i).one, (clock i).small, fun t t0 t1 => ((clock i).shows t t0 t1).trans small, (clock i).runs, (clock i).round⟩
  exact ⟨law, c false, by simpa [both] using c true⟩

/-- **The whole result in one statement.** Take a state `Φ` of length one that never changes and two clocks that the law turns at one rate (`Two`). Take numbers `z o` as in `Dial`. Let `K` be a number of moments and `x` an error of at most `1 / 4`. Count `r ≥ 5 K ^ 2 / x ^ 3` quanta. Let the state keep its squared length, up to `x ^ 4 / (64 K ^ 2)`, when each hand makes `r + K` steps. Then `Φ` is a mixture of histories with `K` moments, up to `x`, in the sense of `Blend`, with one history for each record of the count. -/
theorem histories [Nonempty O] (h : Two U a b ω) (hz : Dial z) {T : ℝ} [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ r) (high : 1 - x ^ 4 / (64 * K ^ 2) ≤ ‖(a ^ (r + K) * b ^ (r + K)) Φ‖ ^ 2) : Blend U a b T ω Φ K (Fin r → O) x := by
  classical
  obtain ⟨fits, e2, b3, b11⟩ := budget hK x0 x1 many
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) many
  have hr : r ≠ 0 := by rintro rfl; exact absurd r0 (by simp)
  have hd : 0 < x / K := by positivity
  have E0 : 0 ≤ x ^ 2 / (8 * K) := by positivity
  have high' : 1 - (x ^ 2 / (8 * K)) ^ 2 ≤ ‖(a ^ (r + K) * b ^ (r + K)) Φ‖ ^ 2 := by rw [e2]; exact high
  have oft := often (z := z) (K := K) (δ := x / K) h.toPair hz one hr hK hd x0 high'
  have high1 : 1 - (x ^ 2 / (8 * K)) ^ 2 ≤ ‖(a ^ (r + 1) * b ^ (r + 1)) Φ‖ ^ 2 := high'.trans (pow_le_pow_left₀ (norm_nonneg _) (high_le h.toPair (by omega) Φ) 2)
  have all := (nearly (z := z) h.toPair hz hr one E0 high1).1.2
  refine ⟨fun s => if Good a b (aim (guess z s)) K (x / K) x (gone a b z r s Φ) then ‖gone a b z r s Φ‖ ^ 2 else 0, fun s => aim (guess z s), fun s => told (both a b (aim (guess z s))) (whole (gone a b z r s Φ)) K ω, fun s => ⟨?_, aim_norm _⟩, ?_, ?_, fun s ps => ?_, fun B Ba Bb => ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · refine le_trans ?_ oft
    linarith
  · refine (Finset.sum_le_sum fun s _ => ?_).trans all
    split_ifs
    · exact le_rfl
    · positivity
  · have g : Good a b (aim (guess z s)) K (x / K) x (gone a b z r s Φ) := by
      by_contra n
      exact ps (if_neg n)
    exact one_history h (rests h rest s) round hK (aim_norm _) x0 fits g
  · have m := time (z := z) h hz (T := T) one rest round hK hr hd E0 x0 fits high' Ba Bb
    have e : ∀ (P : Prop) [Decidable P] (c : ℝ) (y : ℂ), (((if P then c else 0 : ℝ) : ℝ) : ℂ) * y = if P then (c : ℂ) * y else 0 := fun P _ c y => by
      split_ifs
      · rfl
      · rw [Complex.ofReal_zero, zero_mul]
    simp only [e]
    refine m.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith

/-- With at least three settings there is an outcome. -/
theorem mirror_some {L : ℕ} (hL : 3 ≤ L) : Nonempty (Fin L × Bool) := ⟨(⟨0, by omega⟩, true)⟩

/-- **`counted` for a half mirror with `L ≥ 3` settings.** An outcome is a setting `j` and one of the two ports. The setting turns the second wave by `mark L ^ j` before the mirror. Each setting is taken with the same chance. One count does `(a ± conj (mark L ^ j) • b) / (2 √L)` to the state. Everything else is as in `counted`. -/
theorem mirror_counted {L : ℕ} (hL : 3 ≤ L) (h : Pair a b) (hr : r ≠ 0) (full : ‖(a ^ (r + 1) * b ^ (r + 1)) Φ‖ = ‖Φ‖) :
    ∑ s : Fin r → Fin L × Bool, ‖gone a b (mirror L) r s Φ‖ ^ 2 = ‖Φ‖ ^ 2 ∧
    ∑ s : Fin r → Fin L × Bool, ‖b (gone a b (mirror L) r s Φ) - guess (mirror L) s • a (gone a b (mirror L) r s Φ)‖ ^ 2 = 3 / r * ‖Φ‖ ^ 2 ∧
    ∑ s : Fin r → Fin L × Bool, ‖b (gone a b (mirror L) r s Φ) - aim (guess (mirror L) s) • a (gone a b (mirror L) r s Φ)‖ ^ 2 ≤ 12 / r * ‖Φ‖ ^ 2 ∧
    ∀ B : V →L[ℂ] V, B * a = a * B → B * b = b * B → ∑ s : Fin r → Fin L × Bool, ⟪gone a b (mirror L) r s Φ, B (gone a b (mirror L) r s Φ)⟫_ℂ = ⟪Φ, B Φ⟫_ℂ := by
  haveI := mirror_some hL
  exact counted h (mirror_dial hL) hr full

/-- **`histories` for a half mirror with `L ≥ 3` settings.** Count `r ≥ 5 K ^ 2 / x ^ 3` quanta behind a half mirror, each with one of `L` settings taken with the same chance. Then the state `Φ` is a mixture of histories with `K` moments, up to `x`, with one history for each record. Assumed as in `histories`. -/
theorem mirror_histories {L : ℕ} (hL : 3 ≤ L) (h : Two U a b ω) {T : ℝ} [Fact (0 < T)] (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ r) (high : 1 - x ^ 4 / (64 * K ^ 2) ≤ ‖(a ^ (r + K) * b ^ (r + K)) Φ‖ ^ 2) : Blend U a b T ω Φ K (Fin r → Fin L × Bool) x := by
  haveI := mirror_some hL
  exact histories h (mirror_dial hL) one rest round hK x0 x1 many high

#print axioms mirror_dial
#print axioms sum_more
#print axioms gone_more
#print axioms tally_more
#print axioms aim_norm
#print axioms aim_mul
#print axioms self_inner
#print axioms step
#print axioms step_norm
#print axioms click_a
#print axioms click_b
#print axioms gone_a
#print axioms gone_b
#print axioms gone_at_a
#print axioms gone_at_b
#print axioms steps_le
#print axioms steps_a
#print axioms steps_b
#print axioms Kept.less
#print axioms Kept.first
#print axioms Kept.second
#print axioms Kept.pow_first
#print axioms Kept.pow_second
#print axioms kept_of_high
#print axioms norms_succ
#print axioms cross_step
#print axioms cross_succ
#print axioms sizes_step
#print axioms sizes_succ
#print axioms seen_succ
#print axioms norms_zero
#print axioms cross_zero
#print axioms sizes_zero
#print axioms seen_zero
#print axioms norms_bounds
#print axioms cross_bounds
#print axioms sizes_bounds
#print axioms seen_near
#print axioms held
#print axioms seen_bound
#print axioms apart_sq
#print axioms off_eq
#print axioms spread
#print axioms turned
#print axioms aimed
#print axioms spread_aim
#print axioms click_turn
#print axioms gone_turn
#print axioms rests
#print axioms counted
#print axioms nearly
#print axioms high_le
#print axioms crowd
#print axioms good_or
#print axioms often
#print axioms each_record
#print axioms time
#print axioms budget
#print axioms one_history
#print axioms histories
#print axioms mirror_some
#print axioms mirror_counted
#print axioms mirror_histories
end Counted
