import Formal.ClockMixedReferenceCalibration

/-!
Equality of three minima for every tolerance with a feasible reader.
No asymptotic argument is needed. The occupied levels are counted
from the energy probabilities of the actual mixed reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable {ε : ℝ}

def dimensions (H P : Operator X) (ε : ℝ) : Set ℕ :=
  {n | ∃ (Y : Type) (_ : Fintype Y) (D : Device H Y), Fintype.card Y = n ∧ Accurate D P ε}

def occupiedSizes (H P : Operator X) (ε : ℝ) : Set ℕ :=
  {n | ∃ (Y : Type) (_ : Fintype Y) (D : Device H Y), count D = n ∧ Accurate D P ε}

theorem pure_subset : Storage.sizes H P ε ⊆ dimensions H P ε := by
  rintro n ⟨Y,f,r,rfl,T,e,c,b⟩
  let A : Challenge.Reader H Y := ⟨r,T,e,c⟩
  exact ⟨Y,f,lift A,rfl,from_vectors _ A b (fun _ p => lift_yes A p)⟩

theorem below (s : SymmetricOp H) : occupiedSizes H P ε ⊆ Storage.sizes H P ε := by
  rintro n ⟨Y,f,D,rfl,b⟩
  obtain ⟨Z,j,A,m,g⟩ := compress D s
  exact ⟨Z,j,A.r,m,A.T,A.effect,A.conserve,to_vectors D A b g⟩

theorem minimum (s : SymmetricOp H) {n : ℕ} (p : IsLeast (Storage.sizes H P ε) n) :
    IsLeast (dimensions H P ε) n ∧ IsLeast (occupiedSizes H P ε) n := by
  have l : n ∈ dimensions H P ε := pure_subset p.1
  have k : ∀ (Y : Type) [Fintype Y] (D : Device H Y), Accurate D P ε → n ≤ count D :=
    fun Y f D e => p.2 (below s ⟨Y,f,D,rfl,e⟩)
  refine ⟨⟨l,?_⟩,⟨?_,fun _ u => p.2 (below s u)⟩⟩
  · rintro m ⟨Y,f,D,rfl,b⟩
    exact (k Y D b).trans (count_le D)
  obtain ⟨Y,f,D,rfl,b⟩ := l
  exact ⟨Y,f,D,le_antisymm (count_le D) (k Y D b),b⟩

open RankCost Storage

theorem half (s : SymmetricOp H) (b : Sharp P) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      IsLeast (dimensions H P ε) (least H P ε) ∧
      IsLeast (occupiedSizes H P ε) (least H P ε) ∧
      (least H P ε:ℝ) * (Real.sqrt ε)^rank H P ∈ Set.Icc c C := by
  obtain ⟨c,C,h,u,q⟩ := RankCost.half s b
  refine ⟨c,C,h,u,fun ε p e => ?_⟩
  obtain ⟨l,v⟩ := q ε p e
  exact ⟨(minimum s l).1,(minimum s l).2,v⟩

theorem exact_iff (s : SymmetricOp H) (b : Sharp P) :
    (dimensions H P 0).Nonempty ↔ rank H P = 0 := by
  rw [← RankCost.perfect_iff s b]
  constructor
  · rintro ⟨_,Y,f,D,_,g⟩
    exact ⟨_,below s ⟨Y,f,D,rfl,g⟩⟩
  exact fun u => u.mono pure_subset

theorem one (s : SymmetricOp H) (b : Sharp P) (q : rank H P = 0) (e : 0 ≤ ε) :
    IsLeast (dimensions H P ε) 1 ∧ IsLeast (occupiedSizes H P ε) 1 :=
  minimum s (RankCost.unit_cost s b q e)

end ClockNetwork.MixedReference
