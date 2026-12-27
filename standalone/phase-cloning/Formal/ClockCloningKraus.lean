import Formal.ClockCloningReduced

/-!
One finite successful operation, with no shift or covariance
assumption. Index order is input, first output, second output.
Trace nonincrease is imposed on all superpositions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

abbrev Matrix3 (d : ℕ) := ZMod d → ZMod d → ZMod d → ℂ
def applyMap (A : Matrix3 d) (u : Row d) (j k : ZMod d) := ∑ i, A i j k * u i
def normOut (A : Matrix3 d) (u : Row d) :=
  ∑ k, ∑ j, Complex.normSq (applyMap A u j k)
def Contractive (A : J → Matrix3 d) := ∀ u, ∑ r, normOut (A r) u ≤ weight u

def column (A : Matrix3 d) (i : ZMod d) := ∑ k, ∑ j, Complex.normSq (A i j k)

theorem columns (A : J → Matrix3 d) (h : Contractive A) (i : ZMod d) :
    ∑ r, column (A r) i ≤ 1 := by
  simpa [normOut,applyMap,column,weight] using h (fun l => if l = i then 1 else 0)

def charge (i j k : ZMod d) : ℤ := j.val + (k.val:ℤ) - i.val
abbrev Triple (d : ℕ) := ZMod d × ZMod d × ZMod d
def sector (d : ℕ) (x : Triple d) := charge x.1 x.2.1 x.2.2
abbrev Shift (d : ℕ) := Set.range (sector d)

def label (i j k : ZMod d) : Shift d := Set.rangeFactorization (sector d) (i,j,k)
def residue (s : Shift d) := (s.val : ZMod d)

theorem cast (i j k : ZMod d) : residue (label i j k) = j+k-i := by
  change ((charge i j k:ℤ):ZMod d) = _
  simp [charge]

theorem first_unique {s : Shift d} {i j k : ZMod d} (h : label i j k = s) :
    j = i - (k - residue s) := by
  rw [← h,cast]; abel

theorem second_unique {s : Shift d} {i j k : ZMod d} (h : label i j k = s) :
    k = (i-j) + residue s := by
  rw [← h,cast]; abel

end ClockNetwork.Cloning
