import Formal.ClockCircuitReadPair

/-!
A smallest unstable subset is a row circuit. The rows
cannot produce all coordinate data, but every deletion
can. Conversely a row circuit spanning different local
energies is unstable.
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

def Covers (ρ : Mat Z) (S : Finset Z) := ∀ v, Reach ρ S v

structure Circuit (ρ : Mat Z) (S : Finset Z) : Prop where
  dependent : ¬ Covers ρ S
  deletions : ∀ i ∈ S, Covers ρ (S.erase i)

theorem erased (h : Missing ρ S v) (a : i ∈ S) : Covers ρ (S.erase i) := by
  let R := S.erase i
  choose u g p using fun j : R => pair h (mem_of_mem_erase j.property) a
    (ne_of_mem_erase j.property)
  intro z
  refine ⟨∑ j : R, (z j / op ρ (u j) j) • u j,fun k b => ?_⟩
  let r : R := ⟨k,b⟩
  rw [map_sum,Finset.sum_apply,sum_eq_single_of_mem r (mem_univ _)]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ (g r)
  intro j _ e
  have n : k ≠ j.val := fun t => e (Subtype.ext t.symm)
  rw [map_smul,Pi.smul_apply,smul_eq_mul,
    p j k (mem_of_mem_erase b) n (ne_of_mem_erase b),mul_zero]

theorem circuit (h : Minimal F ρ S) : Circuit ρ S := by
  obtain ⟨v,r⟩ := missing h
  exact ⟨fun k => r.absent (k v),fun _ p => erased r p⟩

theorem colored (h : Circuit ρ S) (a : i ∈ S) (b : j ∈ S) (c : F i ≠ F j) :
    Minimal F ρ S := by
  have m := h.dependent
  unfold Covers at m
  push Not at m
  obtain ⟨v,g⟩ := m
  have r : Missing ρ S v := ⟨g,fun i p => h.deletions i p v⟩
  obtain ⟨u,_,e⟩ := changed (g := fun z => (F z : ℂ)) r a b
    (by dsimp only;exact_mod_cast c)
  refine ⟨fun k => e (k (fun x => x) u),fun T z => ?_⟩
  obtain ⟨k,p,d⟩ := exists_of_ssubset z
  apply smaller (S := S.erase k)
  · exact fun _ _ => h.deletions k p _
  intro l q
  exact mem_erase.mpr ⟨fun t => d (t ▸ q),z.1 q⟩

theorem subset {n : ℕ} :
    Enough F ρ n ↔ ∃ S, S.card ≤ n ∧ Circuit ρ S ∧ ∃ i ∈ S, ∃ j ∈ S, F i ≠ F j := by
  constructor
  · intro b
    obtain ⟨S,p,h⟩ := exists_minimal b
    exact ⟨S,p,circuit h,spans h.fails⟩
  rintro ⟨S,p,h,i,a,j,b,c⟩
  exact ⟨S,p,(colored h a b c).fails⟩

end ClockNetwork.CircuitRead
