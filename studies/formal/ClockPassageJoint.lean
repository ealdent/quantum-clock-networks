import Formal.ClockPassagePaths
import Formal.ClockPassageReturn
import Formal.ClockPassageSector

/-!
The paired encoding of x has amplitudes x i on |i,i⟩. Read only the
first index, copy the label to a memory, copy that memory to a witness.
Reading a record and reversing all records are alternative final tests.
-/
noncomputable section
namespace ClockNetwork.Passage
open scoped ComplexConjugate
open Finset Complex

def readAmp (c : Bool) (x : Label → ℂ) (j i : Label) := reader c j i * x i

theorem conditional (c : Bool) (x : Label → ℂ) (j i : Label) :
    2 * readAmp c x j i = phase c j i * x i := by
  unfold readAmp reader
  ring

theorem tick (c : Bool) (x : Label → ℂ) (h : ∑ i, normSq (x i) = 1) (j : Label) :
    ∑ i, normSq (readAmp c x j i) = 1/4 := by
  simp only [readAmp, map_mul, flat, ← mul_sum, h, mul_one]

/-- Ignoring the result gives the same diagonal state for both settings. -/
theorem same_unread (c : Bool) (x : Label → ℂ) (i k : Label) :
    ∑ j, readAmp c x j i * conj (readAmp c x j k) =
      if i = k then x i * conj (x k) else 0 := by
  simp only [readAmp, map_mul, mul_mul_mul_comm (reader c _ i) (x i),
    ← sum_mul, columns]
  split <;> simp

abbrev Wires := Label × Label × Label

def write (w : Wires) : Wires := (w.1, w.2.1 + w.1, w.2.2 + (w.2.1 + w.1))
def erase (w : Wires) : Wires := (w.1, w.2.1 - w.1, w.2.2 - w.2.1)

theorem records (j : Label) : write (j,0,0) = (j,j,j) := by simp [write]
theorem reversible (w : Wires) : erase (write w) = w ∧ write (erase w) = w := by
  simp [erase, write]

theorem undo_reader (c : Bool) (x : Label → ℂ) (i k : Label) :
    ∑ j, conj (reader c j k) * readAmp c x j i = if i = k then x i else 0 := by
  simp_rw [readAmp, ← mul_assoc, mul_comm (conj _), ← sum_mul, columns]
  split <;> simp

theorem diagonal (c : Bool) (x : Label → ℂ) (j i : Label) :
    conj (reader c j i) * readAmp c x j i = x i / 4 := by
  rw [readAmp, ← mul_assoc, mul_comm (conj _), Complex.mul_conj, flat]
  push_cast
  ring

/-- Project back into the paired subspace after uncopying and applying the
inverse reader. This weaker test needs no knowledge of the original x. -/
theorem paired_return (c : Bool) (x : Label → ℂ) (hx : ∑ i, normSq (x i) = 1)
    {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1) :
    (∑ i, ∑ k, normSq (branch p (fun j => conj (reader c j i) * readAmp c x j i) k)) =
      survival p := by
  have each (i : Label) :
      ∑ k, normSq (branch p (fun j => conj (reader c j i) * readAmp c x j i) k) =
        survival p * normSq (x i) := by
    rw [hidden_copy h u]
    simp only [diagonal, Fin.sum_univ_four]
    rw [show x i/4 + x i/4 + x i/4 + x i/4 = x i by ring]
    norm_num [survival, Complex.normSq_div]
    ring
  simp_rw [each, ← mul_sum, hx, mul_one]

/-- With a balanced input, a common disturbance on the label and records
can affect either full-reversal score but cannot split the two scores. -/
theorem blind {M L : Type*} [Fintype M] [Fintype L]
    (K : L → Label × M → Label × M → ℂ) (a : Label → M → ℂ) :
    PassageReturn.echo K (PassageReturn.mid (reader true) a) =
    PassageReturn.echo K (PassageReturn.mid (reader false) a) :=
  PassageReturn.readers K a _ _ (rows true) (rows false)

/-- A different question, tested at readout, before any uncomputation. -/
theorem simultaneous (c : Bool) :
    ∃ D : Label × Label → Label → ℂ, PassageSector.Physical D ∧
      PassageSector.Normalized D ∧ PassageSector.retention D = 3/4 ∧
      PassageSector.score D (phase c) = 3/4 :=
  PassageSector.four_balance _ (phase_norm c) (phase_columns c)

end ClockNetwork.Passage
