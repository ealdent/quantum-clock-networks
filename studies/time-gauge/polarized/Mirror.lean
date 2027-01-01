import Ledger
import Mathlib.Data.Finsupp.SMul

/- The reflection of states. The points come with a reflection, which stands for complex conjugation. The length of a state is the overlap of its reflection with itself. -/
namespace Mirror
open Swaps Ledger
open scoped ComplexConjugate

variable {P : Type*} (v : P → ℂ) (c : P → P)

/-- The reflection of a word. -/
def mirror (w : Word P) : Word P := w.map fun l => (c l.1, l.2)

/-- The reflection of a state. -/
noncomputable def bar (x : States P) : States P := x.sum fun w a => conj a • word (mirror c w)

@[simp] theorem bar_word (w : Word P) : bar c (word w) = word (mirror c w) := by simp [bar, word]

@[simp] theorem bar_zero : bar c 0 = 0 := by simp [bar]

theorem bar_add (x y : States P) : bar c (x + y) = bar c x + bar c y :=
  Finsupp.sum_add_index' (by simp) fun w a b => by rw [map_add, add_smul]

theorem bar_smul (a : ℂ) (x : States P) : bar c (a • x) = conj a • bar c x := by
  rw [bar, Finsupp.sum_smul_index' (by simp), bar, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun w _ => by rw [smul_eq_mul, map_mul, mul_smul]

theorem bar_sum {κ : Type*} (s : Finset κ) (f : κ → States P) : bar c (∑ k ∈ s, f k) = ∑ k ∈ s, bar c (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, bar_add, ih]

/-- A statement about states that holds for words and is kept by sums and multiples holds for all. -/
theorem every {p : States P → Prop} (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (mul : ∀ (a : ℂ) x, p x → p (a • x)) (one : ∀ w, p (word w)) (x : States P) : p x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single w a =>
    have : Finsupp.single w a = a • word w := by simp [word]
    exact this ▸ mul a _ (one w)

theorem bar_put (z : P) (b : Bool) (s : States P) : bar c (put (z, b) s) = put (c z, b) (bar c s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx]
  | one w => simp [mirror]

variable {v c}

theorem bar_take (hc : ∀ z, v (c z) = conj (v z)) (b : Bool) (y : ℂ) (s : States P) : bar c (take v b y s) = take v b (conj y) (bar c s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx]
  | one w =>
    induction w generalizing b with
    | nil =>
      change bar c (take v b y bare) = take v b (conj y) (bar c bare)
      have e : bar c (bare : States P) = bare := bar_word c []
      rw [e, take_bare, take_bare]
      cases b
      · exact e
      · exact bar_zero c
    | cons l r ih =>
      obtain ⟨z, d⟩ := l
      rw [← put_word, take_put, bar_put, take_put, hc]
      split_ifs
      · rw [bar_add, bar_smul, bar_put, bar_put, ih, ih, map_inv₀, map_add, map_add, map_one]
      · rw [bar_smul, bar_put, ih, map_sub, map_inv₀, map_add, map_add, map_one]

theorem bar_turn (s : States P) : bar c (turn s) = turn (bar c s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx]
  | one w =>
    induction w with
    | nil =>
      change bar c (turn bare) = turn (bar c bare)
      have e : bar c (bare : States P) = bare := bar_word c []
      rw [e, turn_bare, bar_zero]
    | cons l r ih =>
      obtain ⟨z, d⟩ := l
      rw [← put_word]
      cases d
      · rw [turn_along, bar_put, bar_put, turn_along, ih]
      · rw [turn_across, bar_add, bar_put, bar_put, bar_put, turn_across, ih]

theorem bar_drift (hc : ∀ z, v (c z) = conj (v z)) (s : States P) : bar c (drift v s) = drift v (bar c s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx]
  | one w =>
    induction w with
    | nil =>
      change bar c (drift v bare) = drift v (bar c bare)
      have e : bar c (bare : States P) = bare := bar_word c []
      rw [e, drift_bare, bar_zero]
    | cons l r ih =>
      obtain ⟨z, d⟩ := l
      rw [← put_word]
      cases d
      · rw [drift_along, bar_add, bar_put, bar_put, bar_put, drift_along, ih, bar_turn]
      · rw [drift_across, bar_add, bar_smul, bar_put, bar_put, drift_across, ih, hc, map_add, map_div₀, map_one, map_ofNat]

theorem clear_bar (s : States P) : clear (bar c s) = conj (clear s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx, smul_eq_mul, map_mul]
  | one w =>
    rw [bar_word]
    simp only [clear, spread_word]
    induction w with
    | nil => simp [mirror, cleared]
    | cons l r ih =>
      obtain ⟨z, d⟩ := l
      cases d
      · simpa [mirror, cleared] using ih
      · simp [mirror, cleared]

/-- Reflecting both states conjugates the overlap. -/
theorem pair_bar (hc : ∀ z, v (c z) = conj (v z)) (s t : States P) : pair v (bar c s) (bar c t) = conj (pair v s t) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, LinearMap.add_apply, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, LinearMap.smul_apply, hx, smul_eq_mul, map_mul]
  | one w =>
    induction w generalizing t with
    | nil =>
      change pair v (bar c bare) (bar c t) = conj (pair v bare t)
      have e : bar c (bare : States P) = bare := bar_word c []
      rw [e, pair_bare, pair_bare, clear_bar]
    | cons l u ih =>
      obtain ⟨y, b⟩ := l
      rw [← put_word, bar_put, pair_put, pair_put, hc, ← bar_take hc, ih]

theorem bar_bar (cc : ∀ z, c (c z) = z) (s : States P) : bar c (bar c s) = s := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [bar_add, hx, hy]
  | mul a x hx => simp only [bar_smul, hx, Complex.conj_conj]
  | one w =>
    have : mirror c (mirror c w) = w := by simp [mirror, Function.comp_def, cc]
    rw [bar_word, bar_word, this]

/-- The overlap is the same both ways, for all states. -/
theorem pair_comm (s t : States P) : pair v s t = pair v t s := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | one u =>
    induction t using every with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | mul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]
    | one w => exact both v u w

#print axioms bar_word
#print axioms bar_zero
#print axioms bar_add
#print axioms bar_smul
#print axioms bar_sum
#print axioms every
#print axioms bar_put
#print axioms bar_take
#print axioms bar_turn
#print axioms bar_drift
#print axioms clear_bar
#print axioms pair_bar
#print axioms bar_bar
#print axioms pair_comm
end Mirror
