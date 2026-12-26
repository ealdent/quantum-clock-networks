import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Two bases for reading the same pair of clock bits. Columns refer to the paired
computational states 00, 01, 10, 11 in this order. The entries are the bra
coefficients of the reader. A conditional probe operation is diagonal, with
entries given by the corresponding row after removing the common factor 1/2.
No elapsed time or prior sequence of operations occurs in these definitions.
-/

noncomputable section
namespace ClockNetwork.Passage
open scoped ComplexConjugate
open Complex (I)

abbrev Label := Fin 4

/-- The cycle uses exponents (0,0), (1,2), (2,0), (3,2) of i.
The grid uses (0,0), (0,2), (2,0), (2,2). -/
def phase (cycle : Bool) (j i : Label) : ℂ :=
  let x : ℂ := if cycle then I else 1
  let a := if j = 0 then 1 else if j = 1 then x else if j = 2 then -1 else -x
  let b : ℂ := if j = 0 ∨ j = 2 then 1 else -1
  if i = 0 then 1 else if i = 1 then b else if i = 2 then a else a * b

def reader (cycle : Bool) (j i : Label) : ℂ := phase cycle j i / 2

theorem unit_phase (c : Bool) (j i : Label) : Complex.normSq (phase c j i) = 1 := by
  cases c <;> fin_cases j <;> fin_cases i <;> simp [phase]

theorem flat (c : Bool) (j i : Label) : Complex.normSq (reader c j i) = 1/4 := by
  norm_num [reader, Complex.normSq_div, unit_phase]

theorem reader_pair (c : Bool) (j i k l : Label) :
    reader c j i * conj (reader c k l) = phase c j i * conj (phase c k l) / 4 := by
  rw [reader, reader, map_div₀, map_ofNat]
  ring

set_option maxHeartbeats 1000000 in
theorem rows (c : Bool) (j k : Label) :
    ∑ i, reader c j i * conj (reader c k i) = if j = k then 1 else 0 := by
  simp_rw [reader_pair, div_eq_mul_inv, ← Finset.sum_mul]
  cases c <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, phase, Complex.I_mul_I] <;> ring

set_option maxHeartbeats 1000000 in
theorem columns (c : Bool) (i k : Label) :
    ∑ j, reader c j i * conj (reader c j k) = if i = k then 1 else 0 := by
  simp_rw [reader_pair, div_eq_mul_inv, ← Finset.sum_mul]
  cases c <;> fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_four, phase, Complex.I_mul_I] <;> ring

/-- The common entry fixes the irrelevant global phase of each operation. -/
theorem anchor (c : Bool) (j : Label) : phase c j 0 = 1 := by
  simp [phase]

theorem origin (c : Bool) (i : Label) : phase c 0 i = 1 := by
  simp [phase]

theorem distinct (c : Bool) (j k : Label) (z : ℂ)
    (h : ∀ i, phase c j i = z * phase c k i) : j = k ∧ z = 1 := by
  have hz : z = 1 := by simpa [anchor] using (h 0).symm
  refine ⟨?_, hz⟩
  have e : reader c j = reader c k := by
    funext i
    simp only [reader, h i, hz, one_mul]
  by_contra hj
  have t := rows c j k
  rw [if_neg hj, e, rows, if_pos rfl] at t
  exact one_ne_zero t

/-- The grid bits add separately modulo two. The same four labels in
the cyclic reader add modulo four. This refers to products of conditional
operations, with no premise that any reading has occurred before another. -/
def compose (c : Bool) (j k : Label) : Label := if c then j + k else j ^^^ k

set_option maxHeartbeats 3000000 in
theorem product (c : Bool) (j k i : Label) :
    phase c j i * phase c k i = phase c (compose c j k) i := by
  cases c <;> fin_cases j <;> fin_cases k <;> fin_cases i <;>
    simp +decide [phase, Complex.I_mul_I]

theorem repeated (c : Bool) (j i : Label) :
    phase c j i ^ 2 = phase c (compose c j j) i := by
  rw [pow_two, product]

theorem grid_square (j i : Label) : phase false j i ^ 2 = 1 := by
  have h : compose false j j = 0 := by fin_cases j <;> decide
  rw [repeated, h, origin]

theorem cyclic (j i : Label) : phase true 1 i ^ j.val = phase true j i := by
  fin_cases j <;> fin_cases i <;>
    simp +decide [phase, Complex.I_mul_I, pow_succ]

theorem period_four (i : Label) : phase true 1 i ^ 4 = 1 := by
  change phase true 1 i ^ (2 * 2 : ℕ) = 1
  rw [pow_mul, repeated, repeated,
    show compose true (compose true 1 1) (compose true 1 1) = 0 by decide, origin]

theorem distinction :
    (∃ j : Label, ∀ z : ℂ, ¬ ∀ i, phase true j i ^ 2 = z) ∧
    (∀ j i : Label, phase false j i ^ 2 = 1) := by
  refine ⟨⟨1, ?_⟩, grid_square⟩
  intro z h
  have e := (h 0).trans (h 2).symm
  simp +decide [phase, pow_two, Complex.I_mul_I] at e
  norm_num at e


theorem phase_norm (c : Bool) (j i : Label) : ‖phase c j i‖ = 1 := by
  rw [Complex.norm_def, unit_phase, Real.sqrt_one]

theorem phase_columns (c : Bool) (i l : Label) :
    ∑ j, phase c j i * conj (phase c j l) = if i = l then (Fintype.card Label : ℂ) else 0 := by
  have h := columns c i l
  simp_rw [reader_pair, div_eq_mul_inv, ← Finset.sum_mul] at h
  rw [← div_eq_mul_inv, div_eq_iff (by norm_num : (4 : ℂ) ≠ 0)] at h
  rw [h]
  split <;> norm_num [Label]

/-- The four orthogonal test inputs are themselves grid rows. The operation
with label j takes input k to their bitwise sum. -/
theorem grid_action (j k i : Label) :
    phase false j i * reader false k i = reader false (compose false j k) i := by
  rw [reader, reader, ← mul_div_assoc, product]

/-- Try to reproduce three grid operations at consecutive, equally spaced
dates. The starting map x is arbitrary. Each preparation k must then use
the same contractive step. In trace distance the ideal grid test states
are orthogonal, so distinct a and c give unit separation. This argument
allows arbitrary contractions on the tested states. It excludes neither
a hidden memory outside that state nor unequal intervals. -/
theorem grid_spacing {X : Type*} [PseudoMetricSpace X]
    (r x : Label → X) (step : X → X)
    (contract : ∀ u v, dist (step u) (step v) ≤ dist u v)
    (a b c : Label) {ε : ℝ}
    (first : ∀ k, dist (x k) (r (compose false a k)) ≤ ε)
    (second : ∀ k, dist (step (x k)) (r (compose false b k)) ≤ ε)
    (third : ∀ k, dist (step (step (x k))) (r (compose false c k)) ≤ ε) :
    dist (r a) (r c) ≤ 4 * ε := by
  let k := compose false a b
  have h : compose false a k = b ∧ compose false b k = a ∧
      compose false b 0 = b ∧ compose false c 0 = c := by
    unfold k
    clear first second third
    revert a b c
    decide
  have e₀ := first k
  have e₁ := second k
  have f₁ := second 0
  have f₂ := third 0
  rw [h.1] at e₀
  rw [h.2.1, dist_comm] at e₁
  rw [h.2.2.1, dist_comm] at f₁
  rw [h.2.2.2] at f₂
  calc
    _ ≤ dist (r a) (step (x k)) + dist (step (x k)) (r c) := dist_triangle ..
    _ ≤ 4 * ε := by
      linarith only [e₀, e₁, f₁, f₂, dist_triangle (x k) (r b) (step (x 0)),
        contract (x k) (step (x 0)), dist_triangle (step (x k)) (step (step (x 0))) (r c)]

end ClockNetwork.Passage
