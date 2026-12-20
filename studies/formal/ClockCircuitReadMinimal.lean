import Formal.ClockBatchBranches

/-!
Choose a smallest subset on which the restricted range
fails energy stability. Some vector is missing there but
can be matched on every one-label deletion.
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

structure Minimal (F : Z → ℝ) (ρ : Mat Z) (S : Finset Z) : Prop where
  fails : Fails F ρ S
  proper : ∀ R, R ⊂ S → Stable F ρ R

structure Missing (ρ : Mat Z) (S : Finset Z) (v : Z → ℂ) : Prop where
  absent : ¬ Reach ρ S v
  rest : ∀ i ∈ S, Reach ρ (S.erase i) v

theorem exists_minimal {n : ℕ} (b : Enough F ρ n) :
    ∃ S, S.card ≤ n ∧ Minimal F ρ S := by
  obtain ⟨R,r,g⟩ := b
  let C := univ.filter (Fails F ρ)
  have a : R ∈ C := mem_filter.mpr ⟨mem_univ _,g⟩
  obtain ⟨S,z,p⟩ := exists_min_image C card ⟨R,a⟩
  refine ⟨S,(p R a).trans r,(mem_filter.mp z).2,fun U h => ?_⟩
  by_contra m
  exact (card_lt_card h).not_ge (p U (mem_filter.mpr ⟨mem_univ _,m⟩))

theorem missing (h : Minimal F ρ S) : ∃ v, Missing ρ S v := by
  have b := h.fails
  unfold Fails Stable at b
  push Not at b
  obtain ⟨g,u,a⟩ := b
  exact ⟨_,a,fun i p => h.proper _ (erase_ssubset p) g u⟩

theorem mismatch (h : Missing ρ S v)
    (e : ∀ j ∈ S.erase i, op ρ w j = v j) : op ρ w i ≠ v i := by
  intro r
  apply h.absent
  refine ⟨w,fun j b => ?_⟩
  by_cases k : j=i
  · rw [k,r]
  exact e j (mem_erase.mpr ⟨k,b⟩)

theorem no_axis (h : Missing ρ S v) (p : i ∈ S)
    (e : ∀ j ∈ S.erase i, op ρ w j = 0) : op ρ w i = 0 := by
  by_contra b
  obtain ⟨u,k⟩ := h.rest i p
  apply h.absent
  refine ⟨u + ((v i - op ρ u i)/op ρ w i) • w,fun j a => ?_⟩
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases t : j=i
  · rw [t,div_mul_cancel₀ _ b];ring
  have l := mem_erase.mpr ⟨t,a⟩
  rw [e j l,mul_zero,add_zero,k j l]

end ClockNetwork.CircuitRead
