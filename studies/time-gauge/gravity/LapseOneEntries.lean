import LapseOneIdentity

/-! # Symmetry propagates the kinetic contact through the polynomial orbit -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

/-- Real matrix elements on powers of one position measurement.
The second difference is the weak double commutator. -/
structure Entries where
  h : ℕ → ℕ → ℝ
  d : ℕ → ℝ
  symm : ∀ j k, h j k = h k j
  law : ∀ j k, h (j+2) k - 2 * h (j+1) (k+1) + h j (k+2) = d (j+k)

variable (t : Entries)

def Entries.diff (j k : ℕ) := t.h (j+1) k - t.h j (k+1)

theorem Entries.exchange (j k : ℕ) :
    t.diff (j+1) k - t.diff j (k+1) = t.d (j+k) := by
  unfold Entries.diff
  linarith only [t.law j k]

theorem Entries.cross (n j k : ℕ) :
    t.diff (j+n) k = t.diff j (k+n) + n * t.d (j+k+n-1) := by
  induction n generalizing j k with
  | zero => simp
  | succ n ih =>
    rw [show j+n.succ = j+n+1 from rfl]
    have e := ih j (k+1)
    have a := t.exchange (j+n) k
    rw [show j+n+k = j+k+n by omega] at a
    rw [show j+(k+1)+n-1 = j+k+n by omega,show k+1+n = k+n.succ by omega] at e
    rw [show j+k+n.succ-1 = j+k+n by omega,Nat.cast_succ]
    linarith only [e,a]

theorem Entries.first (n : ℕ) :
    -2 * (t.h 1 n - t.h 0 (n+1)) = n * t.d (n-1) := by
  have h := t.cross n 0 0
  simp only [zero_add,Entries.diff] at h
  rw [t.symm (n+1) 0,t.symm n 1] at h
  linarith only [h]
#print axioms Entries.exchange
#print axioms Entries.cross
#print axioms Entries.first

end ADM.LapseShell.One
