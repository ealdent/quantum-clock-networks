import Formal.ClockStorageUpper

/-!
Minimize over all finite reference spaces, all Hamiltonians and
all normalized reference states. A feasible dimension attains the minimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

def sizes (H P : Operator X) (ε : ℝ) : Set ℕ :=
  {n | ∃ (Y : Type) (_ : Fintype Y) (r : Reference Y),
    Fintype.card Y = n ∧ reads H P r ε}

def least (H P : Operator X) (ε : ℝ) := sInf (sizes H P ε)

variable {H P : Operator X} {ε : ℝ}
theorem eligible (r : Reference Y) (h : reads H P r ε) :
    Fintype.card Y ∈ sizes H P ε := ⟨Y,_,r,rfl,h⟩

theorem best (h : (sizes H P ε).Nonempty) : least H P ε ∈ sizes H P ε :=
  Nat.sInf_mem h

theorem no_more (r : Reference Y) (h : reads H P r ε) :
    least H P ε ≤ Fintype.card Y := Nat.sInf_le (eligible r h)

theorem no_less (s : SymmetricOp H) (b : Sharp P)
    (L : Z → Link H P) (g : independent L)
    (k : ℕ) (a : Fintype.card Z = 2*k)
    (h : (sizes H P ε).Nonempty) (l : 0 < ε) :
    price L ≤ (least H P ε:ℝ) * ε^k := by
  obtain ⟨W,inst,r,e,m⟩ := best h
  rw [← e]
  exact even L s b g k a l m

def order (H P : Operator X) (k : ℕ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    least H P ε ∈ sizes H P ε ∧ (least H P ε:ℝ)*ε^k ∈ Set.Icc c C

end ClockNetwork.Storage
