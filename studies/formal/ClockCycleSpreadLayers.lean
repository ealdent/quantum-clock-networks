import Formal.ClockCycleSpreadProjectors

/-!
Order the probabilities from largest to smallest and append zero. A projection onto the first j+1 levels has at most min(j+1,d-j-1) partners across the split.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleSpread
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k l : ℕ} {d n : ℕ}
variable {α β γ : ℕ → ℝ} {P Q R : ℕ → Mat Z}

def dropAt (α : ℕ → ℝ) (j : ℕ) := α j - α (j+1)

def depth (d j : ℕ) := min (j+1) (d-(j+1))

def gapAt (d : ℕ) (α : ℕ → ℝ) (i : ℕ) := α i - α (d-1-i)

def term (d : ℕ) (α : ℕ → ℝ) (i j : ℕ) := if i < depth d j then dropAt α j else 0

structure ListOf (d : ℕ) (α : ℕ → ℝ) : Prop where
  end_zero : α d = 0
  ordered : ∀ i j, i ≤ j → j ≤ d → α j ≤ α i

structure Layers (A : Mat Z) (α : ℕ → ℝ) (P : ℕ → Mat Z) : Prop where
  valid : ListOf (Fintype.card Z) α
  piece : ∀ j < Fintype.card Z, Proj (P j)
  count : ∀ j < Fintype.card Z, (P j).trace.re = ((j+1:ℕ):ℝ)
  expand : A = ∑ j ∈ range (Fintype.card Z), dropAt α j • P j

theorem drop_nn (p : ListOf d α) (e : j < d) : 0 ≤ dropAt α j :=
  sub_nonneg.mpr (p.ordered j (j+1) (by omega) e)

theorem gap_nn (p : ListOf d α) (e : i < d/2) : 0 ≤ gapAt d α i :=
  sub_nonneg.mpr (p.ordered _ _ (by omega) (by omega))

theorem telescope (α : ℕ → ℝ) (e : i ≤ j) :
    ∑ l ∈ Ico i j, dropAt α l = α i - α j := by
  unfold dropAt
  rw [sum_Ico_eq_sub _ e,sum_range_sub',sum_range_sub']
  ring

theorem spread (α : ℕ → ℝ) (e : i < d/2) :
    ∑ j ∈ range d, term d α i j = gapAt d α i := by
  have f : (range d).filter (fun j => i < depth d j) = Ico i (d-1-i) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,depth]
    omega
  unfold term
  rw [← sum_filter,f,gapAt,telescope _ (by omega)]

theorem depth_bound (d j : ℕ) : depth d j ≤ d/2 := by
  unfold depth;omega

end ClockNetwork.CycleSpread
