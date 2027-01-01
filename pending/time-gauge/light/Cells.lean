import Wavedial
import Asklight

/- **Several waves of light as one dial with exclusive marks.** There are finitely many waves `k`. A cell is a list of `2 J` neighbouring numbers of quanta for every wave, beginning with `c k`. On a cell each wave has `2 J` marks, as in `Wavedial`, and the marks `b k` of all waves together are one answer. The answers of one cell exclude each other (`exclusive`), and so do the answers of cells that have no pattern of quanta in common (`strangers`). They leave nothing out on the cell (`whole`). `view` is the state of the matter at any angles of the dials. -/
namespace Cells
open ContinuousLinearMap
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_conj turn_zero turn_round full_turn)
open scoped ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The patterns of quanta of the cell that begins with the numbers `c`. -/
noncomputable def box (J : ℕ) (c : κ → ℕ) : Finset (κ →₀ ℕ) := (Fintype.piFinset fun k => Finset.Ico (c k) (c k + 2 * J)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem box_mem {J : ℕ} {c : κ → ℕ} {n : κ →₀ ℕ} : n ∈ box J c ↔ ∀ k, c k ≤ n k ∧ n k < c k + 2 * J := by
  rw [box, Finset.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩ k
    have := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hg k)
    exact this
  · intro h
    exact ⟨n, Fintype.mem_piFinset.mpr fun k => Finset.mem_Ico.mpr (h k), by ext; rfl⟩

/-- All marks: one of `2 J` for each wave. -/
def dials (κ : Type*) [Fintype κ] [DecidableEq κ] (J : ℕ) : Finset (κ → ℕ) := Fintype.piFinset fun _ => Finset.range (2 * J)

theorem dials_mem {J : ℕ} {b : κ → ℕ} : b ∈ dials κ J ↔ ∀ k, b k < 2 * J := by simp [dials]

omit [DecidableEq κ] in
/-- The phase of the pattern `n` at the angles `θ`. -/
noncomputable def phase (n : κ →₀ ℕ) (θ : κ → ℝ) : ℝ := ∑ k, n k * θ k

/-- The angles of the mark `b`. -/
noncomputable def angle (J : ℕ) (b : κ → ℕ) (k : κ) : ℝ := b k * (Real.pi / J)

/-- The state of the matter at the angles `θ` of the dials, on the cell `c`. -/
noncomputable def view (J : ℕ) (c : κ → ℕ) (Φ : (κ →₀ ℕ) → W) (θ : κ → ℝ) : W := ∑ n ∈ box J c, turn (phase n θ) • Φ n

/-- The scale of the marks: one over the root of the number of marks. -/
noncomputable def unit (κ : Type*) [Fintype κ] (J : ℕ) : ℝ := (√((2 * J : ℝ) ^ Fintype.card κ))⁻¹

/-- **The answer "cell `c`, marks `b`"** as a state of the waves. -/
noncomputable def mark (J : ℕ) (c b : κ → ℕ) (n : κ →₀ ℕ) : ℂ := if n ∈ box J c then (unit κ J : ℂ) * turn (-phase n (angle J b)) else 0

/-- **The state in which the matter is left** if the waves give the answer "cell `c`, marks `b`". Its square is the chance of this answer. -/
noncomputable def left (J : ℕ) (Φ : (κ →₀ ℕ) → W) (c b : κ → ℕ) : W := ∑ n ∈ box J c, conj (mark J c b n) • Φ n

theorem left_view (J : ℕ) (Φ : (κ →₀ ℕ) → W) (c b : κ → ℕ) : left J Φ c b = (unit κ J : ℂ) • view J c Φ (angle J b) := by
  rw [left, view, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mark, if_pos hn, map_mul, Complex.conj_ofReal, turn_conj, neg_neg, smul_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem turn_sum (s : Finset κ) (g : κ → ℝ) : turn (∑ k ∈ s, g k) = ∏ k ∈ s, turn (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [turn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, turn_add, ih, mul_comm]

omit [DecidableEq κ] in
theorem unit_sq {J : ℕ} (J0 : J ≠ 0) : unit κ J ^ 2 * (2 * J) ^ Fintype.card κ = 1 := by
  have j : (0 : ℝ) < (2 * J) ^ Fintype.card κ := by positivity
  rw [unit, inv_pow, Real.sq_sqrt j.le, inv_mul_cancel₀ j.ne']

/-- One wave: the phases of all marks add up to zero. -/
theorem one_dial {J : ℕ} (J0 : J ≠ 0) {a n m : ℕ} (hn : a ≤ n ∧ n < a + 2 * J) (hm : a ≤ m ∧ m < a + 2 * J) : ∑ b ∈ Finset.range (2 * J), turn (((n : ℝ) - m) * (b * (Real.pi / J))) = if n = m then (2 * J : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [turn_zero]
  · have k := full_turn J0 (m := (n : ℤ) - m) (by rw [abs_lt]; omega) (by omega) 0
    rw [zero_add, ← Finset.range_eq_Ico] at k
    rw [← k]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    push_cast
    ring

/-- All waves together: the phases of all marks add up to zero, unless the patterns are the same. -/
theorem all_dials {J : ℕ} (J0 : J ≠ 0) {c : κ → ℕ} {n m : κ →₀ ℕ} (hn : n ∈ box J c) (hm : m ∈ box J c) : ∑ b ∈ dials κ J, turn (phase n (angle J b) - phase m (angle J b)) = if n = m then (2 * J : ℂ) ^ Fintype.card κ else 0 := by
  have e : ∀ b : κ → ℕ, turn (phase n (angle J b) - phase m (angle J b)) = ∏ k, turn (((n k : ℝ) - m k) * (b k * (Real.pi / J))) := fun b => by
    rw [← turn_sum, phase, phase, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [angle]; ring
  rw [Finset.sum_congr rfl fun b _ => e b, dials, ← Finset.prod_univ_sum (fun _ => Finset.range (2 * J)) fun k b => turn (((n k : ℝ) - m k) * (b * (Real.pi / J)))]
  rw [Finset.prod_congr rfl fun k _ => one_dial J0 (box_mem.mp hn k) (box_mem.mp hm k)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ : ∃ k, n k ≠ m k := by
      by_contra all
      push_neg at all
      exact h (Finsupp.ext all)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

/-- **The marks see everything on a cell**, also if all dials are turned by fixed angles `x`. -/
theorem all_marks {J : ℕ} (J0 : J ≠ 0) (c : κ → ℕ) (v : (κ →₀ ℕ) → W) (x : κ → ℝ) : ∑ b ∈ dials κ J, ‖∑ n ∈ box J c, turn (phase n fun k => angle J b k + x k) • v n‖ ^ 2 = (2 * J) ^ Fintype.card κ * ∑ n ∈ box J c, ‖v n‖ ^ 2 := by
  have split : ∀ (n : κ →₀ ℕ) (b : κ → ℕ), turn (phase n fun k => angle J b k + x k) = turn (phase n (angle J b)) * turn (phase n x) := fun n b => by
    rw [← turn_add, phase, phase, phase, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  set u : (κ →₀ ℕ) → W := fun n => turn (phase n x) • v n with hu
  have nu : ∀ n, ‖u n‖ = ‖v n‖ := fun n => by rw [hu]; simp only; rw [norm_smul, turn_norm, one_mul]
  have q : ∀ b : κ → ℕ, ((‖∑ n ∈ box J c, turn (phase n fun k => angle J b k + x k) • v n‖ : ℂ)) ^ 2 = ∑ m ∈ box J c, ∑ n ∈ box J c, turn (phase n (angle J b) - phase m (angle J b)) * inner ℂ (u m) (u n) := fun b => by
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ n ∈ box J c, turn (phase n fun k => angle J b k + x k) • v n)).symm.trans ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [split, split, mul_smul, mul_smul, inner_smul_left, inner_smul_right, turn_conj, ← mul_assoc, ← turn_add]
    congr 2
  have k : ((∑ b ∈ dials κ J, ‖∑ n ∈ box J c, turn (phase n fun k => angle J b k + x k) • v n‖ ^ 2 : ℝ) : ℂ) = (((2 * J) ^ Fintype.card κ * ∑ n ∈ box J c, ‖v n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [q]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun n hn => by rw [all_dials J0 hn hm, ite_mul, zero_mul], Finset.sum_ite_eq', if_pos hm, inner_self_eq_norm_sq_to_K, nu]
    rfl
  exact_mod_cast k

/-- **Nothing is left out**: the chances of all marks of a cell together are the chance that the numbers of quanta lie in the cell. -/
theorem whole {J : ℕ} (J0 : J ≠ 0) (Φ : (κ →₀ ℕ) → W) (c : κ → ℕ) : ∑ b ∈ dials κ J, ‖left J Φ c b‖ ^ 2 = ∑ n ∈ box J c, ‖Φ n‖ ^ 2 := by
  have k := all_marks J0 c Φ fun _ => 0
  simp only [add_zero] at k
  have e : ∀ b : κ → ℕ, ‖left J Φ c b‖ ^ 2 = unit κ J ^ 2 * ‖∑ n ∈ box J c, turn (phase n fun k => angle J b k) • Φ n‖ ^ 2 := fun b => by
    rw [left_view, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rfl
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, k, ← mul_assoc, unit_sq J0, one_mul]

/-- **The answers of one cell are exclusive**: states of the waves of length one, each two at right angles. -/
theorem exclusive {J : ℕ} (J0 : J ≠ 0) (c : κ → ℕ) {b b' : κ → ℕ} (hb : b ∈ dials κ J) (hb' : b' ∈ dials κ J) : ∑ n ∈ box J c, conj (mark J c b n) * mark J c b' n = if b = b' then 1 else 0 := by
  have s : (unit κ J : ℂ) * (unit κ J : ℂ) * (2 * J : ℂ) ^ Fintype.card κ = 1 := by
    have := unit_sq (κ := κ) J0
    rw [pow_two] at this
    exact_mod_cast this
  have e : ∀ n ∈ box J c, conj (mark J c b n) * mark J c b' n = (unit κ J : ℂ) * (unit κ J : ℂ) * ∏ k, turn (n k * (((b k : ℤ) - b' k : ℤ) * (Real.pi / J))) := fun n hn => by
    rw [mark, mark, if_pos hn, if_pos hn, map_mul, Complex.conj_ofReal, turn_conj, mul_mul_mul_comm, ← turn_add, ← turn_sum, phase, phase, neg_neg, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [angle, angle]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, box, Finset.sum_map]
  have p := Finset.prod_univ_sum (fun k => Finset.Ico (c k) (c k + 2 * J)) fun k (n : ℕ) => turn (n * (((b k : ℤ) - b' k : ℤ) * (Real.pi / J)))
  simp only [Equiv.coe_toEmbedding, Finsupp.equivFunOnFinite_symm_apply_toFun]
  rw [← p]
  split_ifs with h
  · subst h
    rw [← s]
    congr 1
    simp [turn_zero]
  · obtain ⟨k, hk⟩ : ∃ k, b k ≠ b' k := by
      by_contra all
      push_neg at all
      exact h (funext all)
    have h1 := dials_mem.mp hb k
    have h2 := dials_mem.mp hb' k
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (full_turn J0 (by rw [abs_lt]; omega) (by omega) _), mul_zero]

/-- **Answers of cells without a common pattern are exclusive as well.** -/
theorem strangers {J : ℕ} {c c' : κ → ℕ} (apart : Disjoint (box J c) (box J c')) (b b' : κ → ℕ) (n : κ →₀ ℕ) : conj (mark J c b n) * mark J c' b' n = 0 := by
  by_cases h : n ∈ box J c
  · rw [mark, mark, if_neg (Finset.disjoint_left.mp apart h), mul_zero]
  · rw [mark, if_neg h, map_zero, zero_mul]

omit [DecidableEq κ] in
/-- After `2 J` marks each dial is back. -/
theorem back {J : ℕ} (J0 : J ≠ 0) (n : κ →₀ ℕ) {b b' : κ → ℕ} (same : ∀ k, b k % (2 * J) = b' k % (2 * J)) (x : κ → ℝ) : turn (phase n fun k => angle J b k + x k) = turn (phase n fun k => angle J b' k + x k) := by
  have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0
  have one : ∀ (b : κ → ℕ), turn (phase n fun k => angle J b k + x k) = turn (phase n fun k => angle J (fun k => b k % (2 * J)) k + x k) := fun b => by
    rw [phase, phase, turn_sum, turn_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    have d : ((b k : ℕ) : ℝ) = (b k % (2 * J) : ℕ) + 2 * J * (b k / (2 * J) : ℕ) := by exact_mod_cast (Nat.mod_add_div (b k) (2 * J)).symm
    have e : (n k : ℝ) * (angle J b k + x k) = n k * (angle J (fun k => b k % (2 * J)) k + x k) + ((n k * (b k / (2 * J)) : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [angle, angle, d]
      push_cast
      field_simp
      ring
    rw [e, turn_add, turn_round, one_mul]
  rw [one b, one b']
  simp only [same]

theorem left_back {J : ℕ} (J0 : J ≠ 0) (Φ : (κ →₀ ℕ) → W) (c : κ → ℕ) {b b' : κ → ℕ} (same : ∀ k, b k % (2 * J) = b' k % (2 * J)) : left J Φ c b = left J Φ c b' := by
  rw [left_view, left_view, view, view]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have k := back J0 n same fun _ => 0
  simp only [add_zero] at k
  rw [show phase n (angle J b) = phase n fun k => angle J b k from rfl, k]

#print axioms box_mem
#print axioms dials_mem
#print axioms left_view
#print axioms turn_sum
#print axioms unit_sq
#print axioms one_dial
#print axioms all_dials
#print axioms all_marks
#print axioms whole
#print axioms exclusive
#print axioms strangers
#print axioms back
#print axioms left_back
end Cells
