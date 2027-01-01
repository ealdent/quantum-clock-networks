import Nearnumber
import OneTime

/- **A wave of light as a dial with exclusive marks.** Take `2 J` neighbouring numbers of quanta around `N`. On these numbers there are `2 J` states of the wave, the marks. They exclude each other, and together with the answer "another number of quanta" they are a complete question (`exclusive`, `whole`). Nothing is cut off. If the wave moves by itself, each mark becomes the next one after the time `π / (J f)`, and after one round each mark is back (`steps`, `round`). `left N J φ b` is the state in which the matter is left if the wave shows the mark `b`.

`view N J φ θ` is the same state without the factor for the chance of a mark, for every angle `θ` of the dial. -/
namespace Wavedial
open ContinuousLinearMap Nearnumber
open OneTime (turn turn_norm turn_add)
open scoped ComplexConjugate

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The numbers of quanta that the dial uses: `2 J` neighbours around `N`. -/
noncomputable def block (N : ℝ) (J : ℕ) : Finset ℕ := Finset.Ico (⌊N⌋₊ - J) (⌊N⌋₊ + J)

/-- The mark `b` of the dial, as a state of the wave. -/
noncomputable def mark (N : ℝ) (J b n : ℕ) : ℂ := if n ∈ block N J then (((√(2 * J))⁻¹ : ℝ) : ℂ) * turn (-(n * (b * (Real.pi / J)))) else 0

/-- The state in which the matter is left if the wave shows the mark `b`. Its square is the chance of this answer. -/
noncomputable def left (N : ℝ) (J : ℕ) (φ : ℕ → W) (b : ℕ) : W := ∑ n ∈ block N J, conj (mark N J b n) • φ n

/-- The state of the matter at the angle `θ` of the dial. -/
noncomputable def view (N : ℝ) (J : ℕ) (φ : ℕ → W) (θ : ℝ) : W := ∑ n ∈ block N J, turn (n * θ) • φ n

theorem turn_conj (x : ℝ) : conj (turn x) = turn (-x) := by
  rw [turn, turn, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_round (k : ℕ) : turn (k * (2 * Real.pi)) = 1 := by
  rw [turn, Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem turn_pow (x : ℝ) (n : ℕ) : turn x ^ n = turn (n * x) := by
  rw [turn, turn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem left_view (N : ℝ) (J : ℕ) (φ : ℕ → W) (b : ℕ) : left N J φ b = (((√(2 * J))⁻¹ : ℝ) : ℂ) • view N J φ (b * (Real.pi / J)) := by
  rw [left, view, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mark, if_pos hn, map_mul, Complex.conj_ofReal, turn_conj, neg_neg, smul_smul]

/-- **The wave by itself moves each mark to the next one.** -/
theorem steps {f : ℝ} (f0 : f ≠ 0) (N : ℝ) (J b n : ℕ) : turn (-(f * n) * (Real.pi / (J * f))) * mark N J b n = mark N J (b + 1) n := by
  unfold mark
  split_ifs
  · rw [mul_left_comm, ← turn_add]
    congr 2
    push_cast
    field_simp
    ring
  · rw [mul_zero]

/-- After one round each mark is back. -/
theorem round {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (b n : ℕ) : mark N J (b + 2 * J) n = mark N J b n := by
  unfold mark
  split_ifs
  · have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0
    have e : -((n : ℝ) * (((b + 2 * J : ℕ) : ℝ) * (Real.pi / J))) = -(n * (b * (Real.pi / J))) + -(n * (2 * Real.pi)) := by
      push_cast
      field_simp
      ring
    rw [e, turn_add, ← turn_conj (n * (2 * Real.pi)), turn_round, map_one, one_mul]
  · rfl

/-- All numbers of a full turn add up to zero. -/
theorem full_turn {J : ℕ} (J0 : J ≠ 0) {m : ℤ} (small : |m| < 2 * J) (m0 : m ≠ 0) (a : ℕ) : ∑ n ∈ Finset.Ico a (a + 2 * J), turn (n * (m * (Real.pi / J))) = 0 := by
  have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0
  have z1 : turn (m * (Real.pi / J)) ≠ 1 := fun e => by
    rw [turn, Complex.exp_eq_one_iff] at e
    obtain ⟨k, hk⟩ := e
    have q : ((m * (Real.pi / J) : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
      push_cast
      ring
    have r : (m : ℝ) * (Real.pi / J) = k * (2 * Real.pi) := by exact_mod_cast q
    have s : (m : ℝ) = k * (2 * J) := by
      have p := Real.pi_ne_zero
      field_simp at r
      linarith
    have s' : m = k * (2 * J) := by exact_mod_cast s
    rw [s', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * J)] at small
    have J1 : (0 : ℤ) < 2 * J := by positivity
    have : |k| < 1 := by nlinarith
    rw [Int.abs_lt_one_iff] at this
    exact m0 (by rw [s', this, zero_mul])
  have g := geom_sum_eq z1 (2 * J)
  have top : turn (m * (Real.pi / J)) ^ (2 * J) = 1 := by
    rw [turn_pow, turn, Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    have e : ((2 * J : ℕ) : ℝ) * (m * (Real.pi / J)) = m * (2 * Real.pi) := by push_cast; field_simp
    rw [e]
    push_cast
    ring
  rw [top, sub_self, zero_div] at g
  rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  have e : ∀ k ∈ Finset.range (2 * J), turn (((a + k : ℕ) : ℝ) * (m * (Real.pi / J))) = turn (a * (m * (Real.pi / J))) * turn (m * (Real.pi / J)) ^ k := fun k _ => by
    rw [turn_pow, ← turn_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, g, mul_zero]

theorem block_eq {N : ℝ} {J : ℕ} (le : J ≤ ⌊N⌋₊) : block N J = Finset.Ico (⌊N⌋₊ - J) (⌊N⌋₊ - J + 2 * J) := by
  rw [block]
  congr 1
  omega

theorem share {J : ℕ} (J0 : J ≠ 0) : (((2 * J : ℝ)⁻¹ : ℝ) : ℂ) * ((2 * J : ℕ) : ℂ) = 1 := by
  have j : (2 * J : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast J0)
  push_cast
  exact inv_mul_cancel₀ j

/-- **The marks are exclusive answers**: states of the wave of length one, each two at right angles. -/
theorem exclusive {N : ℝ} {J : ℕ} (J0 : J ≠ 0) (le : J ≤ ⌊N⌋₊) {b c : ℕ} (hb : b < 2 * J) (hc : c < 2 * J) : ∑ n ∈ block N J, conj (mark N J b n) * mark N J c n = if b = c then 1 else 0 := by
  have j : (0 : ℝ) < 2 * J := by positivity
  have s : (((√(2 * J))⁻¹ : ℝ) : ℂ) * (((√(2 * J))⁻¹ : ℝ) : ℂ) = (((2 * J : ℝ))⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt j.le]
  have e : ∀ n ∈ block N J, conj (mark N J b n) * mark N J c n = (((2 * J : ℝ))⁻¹ : ℝ) * turn (n * (((b : ℤ) - c : ℤ) * (Real.pi / J))) := fun n hn => by
    rw [mark, mark, if_pos hn, if_pos hn, map_mul, Complex.conj_ofReal, turn_conj, mul_mul_mul_comm, s, ← turn_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, block_eq le]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, mul_zero, turn_zero, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul, mul_one]
    exact share J0
  · rw [full_turn J0 (by rw [abs_lt]; omega) (by omega), mul_zero]

/-- **The marks leave nothing out**: the chances of all marks together are the chance that the number of quanta is one of the `2 J` numbers. -/
theorem whole {N : ℝ} {J : ℕ} (J0 : J ≠ 0) (φ : ℕ → W) : ∑ b ∈ Finset.range (2 * J), ‖left N J φ b‖ ^ 2 = ∑ n ∈ block N J, ‖φ n‖ ^ 2 := by
  have j : (0 : ℝ) < 2 * J := by positivity
  have s : (((√(2 * J))⁻¹ : ℝ) : ℂ) * (((√(2 * J))⁻¹ : ℝ) : ℂ) = (((2 * J : ℝ))⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt j.le]
  have sum : ∀ n ∈ block N J, ∀ m ∈ block N J, ∑ b ∈ Finset.range (2 * J), mark N J b n * conj (mark N J b m) = if n = m then 1 else 0 := fun n hn m hm => by
    have e : ∀ b ∈ Finset.Ico 0 (0 + 2 * J), mark N J b n * conj (mark N J b m) = (((2 * J : ℝ))⁻¹ : ℝ) * turn (b * (((m : ℤ) - n : ℤ) * (Real.pi / J))) := fun b _ => by
      rw [mark, mark, if_pos hn, if_pos hm, map_mul, Complex.conj_ofReal, turn_conj, mul_mul_mul_comm, s, ← turn_add]
      congr 2
      push_cast
      ring
    rw [Finset.range_eq_Ico, ← zero_add (2 * J), Finset.sum_congr rfl e, ← Finset.mul_sum]
    split_ifs with h
    · subst h
      simp only [sub_self, Int.cast_zero, zero_mul, mul_zero, turn_zero, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul, mul_one]
      exact share J0
    · rw [block, Finset.mem_Ico] at hn hm
      rw [full_turn J0 (by rw [abs_lt]; omega) (by omega), mul_zero]
  have c : ((∑ b ∈ Finset.range (2 * J), ‖left N J φ b‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ block N J, ‖φ n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have q : ∀ b, ((‖left N J φ b‖ : ℂ)) ^ 2 = ∑ n ∈ block N J, ∑ m ∈ block N J, mark N J b n * conj (mark N J b m) * inner ℂ (φ n) (φ m) := fun b => by
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (left N J φ b)).symm.trans ?_
      rw [left, sum_inner]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_conj, mul_assoc]
    simp only [q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun m hm => by rw [sum n hn m hm, ite_mul, one_mul, zero_mul], Finset.sum_ite_eq, if_pos hn, inner_self_eq_norm_sq_to_K]
    rfl
  exact_mod_cast c

#print axioms turn_conj
#print axioms turn_zero
#print axioms turn_round
#print axioms turn_pow
#print axioms left_view
#print axioms steps
#print axioms round
#print axioms full_turn
#print axioms block_eq
#print axioms share
#print axioms exclusive
#print axioms whole
end Wavedial
