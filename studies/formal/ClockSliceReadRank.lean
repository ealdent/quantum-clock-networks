import Formal.ClockSliceReadAugment

/-!
Test each populated energy sector once. No enumeration of subsets, candidate detectors or starting times is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SliceRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}


theorem increase {g : Z → ℂ} :
    (rows ρ S).rank < (joined ρ S g).rank ↔ ∃ v, ¬Reach ρ S (g * op ρ v) := by
  constructor
  · intro a
    by_contra! h
    have b : LinearMap.range (joined ρ S g).mulVecLin ≤
        LinearMap.range (rows ρ S).mulVecLin := by
      rintro _ ⟨u,rfl⟩
      rw [action]
      exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (in_range.mpr (h _))
    exact a.not_ge (Submodule.finrank_mono b)
  rintro ⟨v,h⟩
  by_contra! a
  have e := Submodule.eq_of_le_of_finrank_le (subset ρ S g) a
  apply h
  rw [← in_range,e]
  exact ⟨Sum.elim 0 v,by rw [block,map_zero,zero_add]⟩

def sector (W : Z → ℝ) (z : ℝ) := univ.filter fun i => W i = z

def Jump (W : Z → ℝ) (ρ : Mat Z) (g : Z → ℂ) :=
  ∃ z ∈ PhaseDrift.bins W, (rows ρ (sector W z)).rank < (joined ρ (sector W z) g).rank

theorem jump {g : Z → ℂ} : Conflict W ρ g ↔ Jump W ρ g := by
  constructor
  · rintro ⟨S,c,a,b⟩
    obtain ⟨i,p⟩ : S.Nonempty := by
      by_contra e
      exact b fun i q => (e ⟨i,q⟩).elim
    refine ⟨W i,mem_image_of_mem _ (mem_univ _),increase.mpr (obstruction.mpr
      ⟨S,fun j r => mem_filter.mpr ⟨mem_univ _,a j r i p⟩,c,b⟩)⟩
  rintro ⟨z,_,m⟩
  obtain ⟨S,q,c,r⟩ := obstruction.mp (increase.mp m)
  exact ⟨S,c,fun i p j h =>
    ((mem_filter.mp (q p)).2).trans (mem_filter.mp (q h)).2.symm,r⟩

theorem rank_test (h : State ρ) (p : UnitPhases D) (q : UnitPhases E) :
    Reports W ρ D E ↔ Jump W ρ (E / D) :=
  (uniform h p q).trans ((criterion h p q).trans jump)

end ClockNetwork.SliceRead
