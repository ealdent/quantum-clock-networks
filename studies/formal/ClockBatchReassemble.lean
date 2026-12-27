import Formal.ClockBatchProject

/-!
Each tuple of n labels uses at most n distinct labels.
Decompose into exact sets of used labels by finite
induction. This recovers the full product after checking
all restrictions of size at most n.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def piece (S : Finset Z) (v : (I → Z) → ℂ) (x : I → Z) :=
  if alphabet x = S then v x else 0

variable {u : (I → Z) → ℂ}

omit [Fintype Z] in
theorem decompose (u : (I → Z) → ℂ) (S : Finset Z) :
    ∑ R ∈ S.powerset, piece R u = cut S u := by
  funext x
  simp [piece,cut]

omit [Fintype Z] in
theorem individual (b : ∀ S : Finset Z, S.card ≤ Fintype.card I → M (cut S u) = 0)
    (S : Finset Z) : M (piece S u) = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases a : S.card ≤ Fintype.card I
    · have k := b S a
      rw [← decompose,map_sum,sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))] at k
      · exact k
      exact fun R h e => ih R (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h,e⟩)
    have v : piece S u = 0 := by
      funext x
      rw [piece,if_neg (fun e : alphabet x = S => a (e ▸ size x))];rfl
    rw [v,map_zero]

theorem assembly (b : ∀ S : Finset Z, S.card ≤ Fintype.card I → M (cut S u) = 0) :
    M u = 0 := by
  have e : cut univ u = u := by funext x;simp [cut]
  rw [← e,← decompose,map_sum]
  exact sum_eq_zero fun S _ => individual b S

end ClockNetwork.Batch
