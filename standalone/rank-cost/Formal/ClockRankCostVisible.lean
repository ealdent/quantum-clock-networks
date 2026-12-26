import Formal.ClockChallengeClock

/-!
Use all energy pairs connected by the binary test. A Link can
use arbitrary vectors inside degenerate eigenspaces. For a finite
Hermitian generator this gives a finite set of real differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

def visible (H P : Operator X) := Set.range (@Link.gap X _ H P)
def space (H P : Operator X) := Submodule.span ℚ (visible H P)
def rank (H P : Operator X) := Module.finrank ℚ (space H P)

theorem finite (s : SymmetricOp H) (P : Operator X) : (visible H P).Finite := by
  let B := Reservoir.energyBasis s
  let f := fun p : Fin (Fintype.card X) × Fin (Fintype.card X) => B.energy p.1-B.energy p.2
  apply (Set.finite_range f).subset
  rintro x ⟨L,rfl⟩
  have u : L.u ≠ 0 := by
    intro d
    exact L.visible (by simp [d,dot])
  have v : L.v ≠ 0 := by
    intro d
    exact L.visible (by simp [d,dot])
  obtain ⟨⟨_,i,rfl⟩,a⟩ := Storage.cover B L.x ⟨L.u,u,L.first⟩
  obtain ⟨⟨_,j,rfl⟩,b⟩ := Storage.cover B L.y ⟨L.v,v,L.second⟩
  exact ⟨(i,j),congrArg₂ (· - ·) a.symm b.symm⟩

theorem link_mem (L : Link H P) : L.gap ∈ space H P :=
  Submodule.subset_span (Set.mem_range_self L)

theorem independent {I : Type} [Fintype I] {x : I → ℝ} (h : LinearIndependent ℚ x) :
    Independent x := by
  intro z e
  apply Fintype.linearIndependent_iff.mp (h.restrict_scalars' ℤ) z
  simpa only [zsmul_eq_mul] using e

end ClockNetwork.RankCost
