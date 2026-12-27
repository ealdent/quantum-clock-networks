import Formal.ClockCircuitReadRows

/-!
The restricted row rank of a circuit is exactly its
size minus one. This gives a finite matrix test and
bounds the threshold by the state rank plus one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircuitRead
open Readout Resonance Register Offset Apparatus Grouped

open Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def rows (ρ : Mat Z) (S : Finset Z) := ρ.submatrix (fun i : S => i.val) id

theorem full :
    Covers ρ S ↔ (rows ρ S).rank = S.card := by
  have a : Covers ρ S ↔ Function.Surjective (rows ρ S).mulVecLin := by
    constructor
    · intro h v
      obtain ⟨u,p⟩ := h (fun i => if b : i ∈ S then v ⟨i,b⟩ else 0)
      refine ⟨u,funext fun i => ?_⟩
      change op ρ u i.val = v i
      simpa only [dif_pos i.property] using p i.val i.property
    intro h v
    obtain ⟨u,p⟩ := h (fun i => v i.val)
    exact ⟨u,fun i b => congrFun p ⟨i,b⟩⟩
  rw [a,← LinearMap.range_eq_top,Matrix.rank]
  constructor
  · intro h
    rw [h,finrank_top,Module.finrank_pi,Fintype.card_coe]
  intro h
  apply Submodule.eq_top_of_finrank_eq
  rw [h,Module.finrank_pi,Fintype.card_coe]

theorem rank (h : Circuit ρ S) :
    (rows ρ S).rank + 1 = S.card ∧ S.card ≤ ρ.rank + 1 := by
  have g := (rows ρ S).rank_le_card_height
  rw [Fintype.card_coe] at g
  have l := lt_of_le_of_ne g (fun e => h.dependent (full.mpr e))
  obtain ⟨i,p⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt l)
  have r : (rows ρ (S.erase i)).rank ≤ (rows ρ S).rank :=
    Matrix.rank_submatrix_le (fun j : S.erase i => (⟨j.val,mem_of_mem_erase j.property⟩ : S))
      (Equiv.refl Z) (rows ρ S)
  rw [full.mp (h.deletions i p),card_erase_of_mem p] at r
  have u : (rows ρ S).rank ≤ ρ.rank :=
    Matrix.rank_submatrix_le (fun j : S => j.val) (Equiv.refl Z) ρ
  omega

theorem bound (h : Minimal F ρ S) : S.card ≤ ρ.rank + 1 := (rank (circuit h)).2

theorem test :
    Circuit ρ S ↔ (rows ρ S).rank + 1 = S.card ∧
      ∀ i ∈ S, (rows ρ (S.erase i)).rank = S.card - 1 := by
  constructor
  · intro h
    exact ⟨(rank h).1,fun i b => (full.mp (h.deletions i b)).trans (card_erase_of_mem b)⟩
  rintro ⟨p,k⟩
  refine ⟨fun h => ?_,fun i b => full.mpr ?_⟩
  · rw [full.mp h] at p
    omega
  rw [k i b,card_erase_of_mem b]

theorem capped :
    Enough F ρ (ρ.rank + 1) ↔ Fails F ρ univ := by
  constructor
  · rintro ⟨S,_,p⟩ h
    exact p (smaller h (subset_univ _))
  intro p
  obtain ⟨S,_,h⟩ := exists_minimal (Batch.all.mpr p)
  exact ⟨S,bound h,h.fails⟩

end ClockNetwork.CircuitRead
