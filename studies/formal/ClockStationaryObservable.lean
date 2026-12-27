import Formal.ClockStationaryUnique

/-!
One fixed law and all stationary inputs. The binary statistics of
any effect are reproducible without an auxiliary timing reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable {M N : Operator X} (s : SymmetricOp H)
open Selection Reservoir

theorem restriction {E : I → ℝ} (B : Bands H E) (M : Operator X) (s : SymmetricOp H) :
    restricted H M (pinch B M) := by
  intro x u e
  by_cases a : u=0
  · simp [a,mean,dot]
  have b : ∃ i, E i = x := by
    by_contra! h
    have z (i : I) : B.part i u = 0 := by
      have w := B.acts s i u
      rw [e,map_smul] at w
      have r : (x:ℂ) ≠ E i := by exact_mod_cast (h i).symm
      exact (smul_eq_zero.mp (show ((x:ℂ)-E i) • B.part i u=0 by
        rw [sub_smul,w,sub_self])).resolve_left (sub_ne_zero.mpr r)
    exact a (by rw [← B.total u];simp [z])
  obtain ⟨i,rfl⟩ := b
  exact agrees B M s i u e

include s
theorem reference_free (m : Effect M) :
    ∃! N, Effect N ∧ Commute H N ∧ restricted H M N := by
  let B := Reservoir.energyBasis s
  let Q : Bands H (fun i : Set.range B.energy => i.val) :=
    fromLevels s Subtype.val_injective (Storage.cover B)
  refine ⟨pinch Q M,⟨effect Q M m,conserved Q M s,restriction Q M s⟩,?_⟩
  exact fun _ w => unique Q m w.1 w.2.1 w.2.2

omit s in
theorem mixture (h : restricted H M N) (w : Z → ℝ) (e : Z → ℝ) (u : Z → X → ℂ)
    (p : ∀ j, Eigen H (e j) (u j)) :
    ∑ j, w j * mean N (u j) = ∑ j, w j * mean M (u j) :=
  sum_congr rfl fun j _ => by rw [h _ _ (p j)]

end ClockNetwork.Stationary
