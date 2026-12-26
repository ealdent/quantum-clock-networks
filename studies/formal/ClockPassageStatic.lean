import Formal.ClockPassageJoint

/-!
A stationary explanation of all terminal data, on the same input space.
Allow one joint readout of the paired source, controlled by the independent
choice of experiment. This allows global access. It need not reproduce
intermediate systems that are handed to independent observers.
-/
noncomputable section
namespace ClockNetwork.PassageStatic
open ClockNetwork.Passage
open scoped ComplexConjugate
open Complex Finset

abbrev Pair := Label × Label

variable {X Y : Type*} [Fintype Y]

/-- A fine-grained measurement, retaining environmental indices. -/
def Complete [DecidableEq X] (T : Y → X → ℂ) : Prop :=
  ∀ a b, ∑ y, conj (T y a) * T y b = if a = b then 1 else 0

/-- T describes everything from |j,j,j⟩|i⟩ to the final outcome y.
It can include reversing the copies, testing against either preparation,
or measuring an arbitrary joint effect with a dilation. -/
def terminal (c : Bool) (T : Y → Pair → ℂ) (x : Label → ℂ) (y : Y) :=
  ∑ i, ∑ j, T y (j,i) * readAmp c x j i

def row (c : Bool) (T : Y → Pair → ℂ) (y : Y) (i : Label) :=
  ∑ j, T y (j,i) * reader c j i

theorem row_complete (c : Bool) (T : Y → Pair → ℂ) (ht : Complete T) :
    Complete (row c T) := by
  intro i k
  have factor (j l : Label) :
      ∑ y, conj (T y (j,i) * reader c j i) * (T y (l,k) * reader c l k) =
      (if (j,i) = (l,k) then 1 else 0) * (conj (reader c j i) * reader c l k) := by
    rw [← ht, sum_mul]
    exact sum_congr rfl fun _ _ => by rw [map_mul]; ring
  simp only [row, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  have swap (l : Label) :
      (∑ y, ∑ j, conj (T y (j,i) * reader c j i) * (T y (l,k) * reader c l k)) =
      ∑ j, (if (j,i) = (l,k) then 1 else 0) * (conj (reader c j i) * reader c l k) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => factor j l
  simp_rw [swap]
  by_cases h : i = k
  · subst k
    simpa [ite_mul, mul_comm] using columns c i i
  · simp [h]

/-- Extra outcomes resolve mismatches. No unmatched state is discarded. -/
def direct (c : Bool) (T : Y → Pair → ℂ) : Y ⊕ Pair → Pair → ℂ
  | .inl y, u => if u.1 = u.2 then row c T y u.1 else 0
  | .inr w, u => if u.1 ≠ u.2 ∧ w = u then 1 else 0

theorem complete (c : Bool) (T : Y → Pair → ℂ) (ht : Complete T) :
    Complete (direct c T) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Fintype.sum_sum_type]
  have h := row_complete c T ht i k
  by_cases a : i = j <;> by_cases b : k = l
  · subst j l
    simpa [direct] using h
  · subst j
    simp [direct, b]
    grind
  · subst l
    simp [direct, a]
    grind
  · simp [direct, a, b, mul_ite, apply_ite (conj : ℂ → ℂ)]
    grind

def energy (u : Pair) : ℂ := if u.1 = u.2 then 0 else 1
def source (x : Label → ℂ) (u : Pair) : ℂ := if u.1 = u.2 then x u.1 else 0

theorem stationary (x : Label → ℂ) (u : Pair) : energy u * source x u = 0 := by
  unfold energy source
  split <;> simp

/- Every effect commutes with the mismatch penalty, entry by entry. -/
omit [Fintype Y] in
theorem conserving (c : Bool) (T : Y → Pair → ℂ) (y : Y ⊕ Pair) (u v : Pair) :
    energy u * (conj (direct c T y u) * direct c T y v) =
      (conj (direct c T y u) * direct c T y v) * energy v := by
  cases y <;> by_cases a : u.1 = u.2 <;> by_cases b : v.1 = v.2 <;> simp [energy,direct,a,b]

/- Equality of individual amplitudes, for every input x at once. -/
omit [Fintype Y] in
theorem exact_output (c : Bool) (T : Y → Pair → ℂ) (x : Label → ℂ) (out : Y ⊕ Pair) :
    ∑ u, direct c T out u * source x u = Sum.elim (terminal c T x) (fun _ => 0) out := by
  rw [Fintype.sum_prod_type]
  cases out with
  | inl y =>
    simp [source, direct, ite_mul, row, sum_mul, terminal, readAmp, mul_assoc]
  | inr w =>
    simp [source, direct, mul_ite]

/-- Fixed response to classical program s. The paired input is unchanged
across settings. The same construction works for arbitrary x and all s. -/
theorem single_test {S : Type*} (setting : S → Bool) (T : S → Y → Pair → ℂ)
    (ht : ∀ s, Complete (T s)) :
    ∃ M : S → Y ⊕ Pair → Pair → ℂ, ∀ s,
      Complete (M s) ∧
      (∀ y u v, energy u * (conj (M s y u) * M s y v) =
        (conj (M s y u) * M s y v) * energy v) ∧
      ∀ x out, ∑ u, M s out u * source x u =
        Sum.elim (terminal (setting s) (T s) x) (fun _ => 0) out :=
  ⟨fun s => direct (setting s) (T s), fun s =>
    ⟨complete _ _ (ht s), conserving _ _, exact_output _ _⟩⟩

/-- Alternative implementation when feedback and phase rotations are free.
A clock reader independent of the choice of terminal test can transfer the
logical input to the probe by sending one four-valued answer. -/
theorem decode (b : Bool) (x : Label → ℂ) (j i : Label) :
    conj (phase b j i) * readAmp b x j i = x i / 2 := by
  rw [readAmp, reader, ← mul_assoc, ← mul_div_assoc, mul_comm (conj _),
    Complex.mul_conj, unit_phase]
  push_cast
  ring

/- Each of the four intermediate answers supplies a quarter of every
terminal probability. The clock setting b need not be the simulated c. -/
omit [Fintype Y] in
theorem feedback (b c : Bool) (T : Y → Pair → ℂ) (x : Label → ℂ) (y : Y) :
    ∑ j, normSq (∑ i, row c T y i * (conj (phase b j i) * readAmp b x j i)) =
      normSq (terminal c T x y) := by
  have e (j : Label) :
      ∑ i, row c T y i * (conj (phase b j i) * readAmp b x j i) = terminal c T x y / 2 := by
    simp_rw [decode, row, sum_mul, terminal, readAmp, ← mul_assoc, ← mul_div_assoc]
    simp only [div_eq_mul_inv, ← sum_mul]
  simp_rw [e]
  norm_num [Fin.sum_univ_four, Complex.normSq_div]
  ring

/-- A terminal projection onto the original balanced source after undo,
computed as the overlap at the recorded stage. -/
def plus (c : Bool) (x : Label → ℂ) :=
  normSq (∑ i, ∑ j, conj (reader c j i / 2) * readAmp c x j i)

theorem plus_score (c : Bool) (x : Label → ℂ) :
    plus c x = normSq (∑ i, x i / 2) := by
  unfold plus
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp_rw [map_div₀, map_ofNat, div_mul_eq_mul_div, diagonal]
  rw [Fin.sum_univ_four]
  ring

theorem separated (c : Bool) :
    plus c (reader false 0) = 1 ∧ plus c (reader false 1) = 0 := by
  simp only [plus_score]
  have h (k : Label) : (∑ i, reader false k i / 2) = if k = 0 then 1 else 0 := by
    have aux : ∀ i, reader false k i / 2 = reader false k i * conj (reader false 0 i) := by
      intro i
      rw [show reader false 0 i = phase false 0 i / 2 from rfl, origin, map_div₀, map_one, map_ofNat]
      ring
    simp_rw [aux, rows]
  simp [h]

/-- A test confined to one half sees only the common diagonal, even if
it has a private apparatus. At least one absolute error is ≥ 1/2. -/
def marginal (w : Label → ℝ) (x : Label → ℂ) := ∑ i, w i * normSq (x i)

theorem local_gap (c : Bool) (w : Label → ℝ) {ε : ℝ}
    (h : ∀ k : Label, |plus c (reader false k) - marginal w (reader false k)| ≤ ε) :
    1/2 ≤ ε := by
  have a := (abs_le.mp (h 0)).2
  have b := (abs_le.mp (h 1)).1
  rw [(separated c).1] at a
  rw [(separated c).2] at b
  simp only [marginal, flat] at a b
  linarith

end ClockNetwork.PassageStatic
