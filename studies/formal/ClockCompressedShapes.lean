import Formal.ClockCompressedSize

/-!
A family of positions up to common translation has a unique
representative touching zero. Count them by removing positive tuples.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

abbrev Row (n k : ℕ) := Fin k → Fin n
def raised {n k : ℕ} (y : Row n k) := ∀ i, 0 < (y i).val
abbrev Flat (n k : ℕ) := {y : Row n k // ¬raised y}

variable {n k : ℕ}
theorem touches (b : Flat n k) : ∃ i, (b.val i).val = 0 := by
  by_contra! h
  exact b.property fun i => Nat.pos_of_ne_zero (h i)

def stepUp (n k : ℕ) : Row (n-1) k ≃ {x : Row n k // raised x} where
  toFun x := ⟨fun i => ⟨(x i).val+1,by have := (x i).isLt;omega⟩,fun i => Nat.succ_pos _⟩
  invFun x i := ⟨(x.val i).val-1,by have := x.property i;have := (x.val i).isLt;omega⟩
  left_inv x := by
    funext i
    rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.sub_add_cancel (x.property i)

def ways (n k : ℕ) := n^k-(n-1)^k

theorem count (n k : ℕ) : Fintype.card (Flat n k) = ways n k := by
  unfold Flat
  rw [Fintype.card_subtype_compl,← Fintype.card_congr (stepUp n k)]
  simp [Row,ways]

variable [NeZero k]
def high (v : Row n k) := univ.sup (fun i => (v i).val)
def widthOf (x : Flat n k) := n-1-high x.val

omit [NeZero k] in
theorem slack (x : Flat n k) (i : Fin k) :
    (x.val i).val + widthOf x < n := by
  have a : (x.val i).val ≤ high x.val := le_sup (f:=fun j => (x.val j).val) (mem_univ i)
  have h := (x.val i).isLt
  unfold widthOf
  omega

theorem fits (x : Flat n k) (j : ℕ) (p : ∀ i, (x.val i).val + j < n) :
    j ≤ widthOf x := by
  have l : high x.val ≤ n-1-j := Finset.sup_le fun i _ => by have := p i;omega
  have h := p 0
  unfold widthOf
  omega

end ClockNetwork.Compressed
