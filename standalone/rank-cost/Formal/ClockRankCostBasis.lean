import Formal.ClockRankCostVisible

/-!
Select an actual visible link for each direction in a basis.
Project all energies rationally onto the visible span. This map
only names new level values on a finite spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

theorem links (s : SymmetricOp H) (P : Operator X) :
    ∃ L : Fin (rank H P) → Link H P, Storage.independent L := by
  obtain ⟨A,d,e,h⟩ := exists_linearIndependent ℚ (visible H P)
  letI := ((finite s P).subset d).fintype
  have n : Fintype.card A = rank H P := by
    have m : Set.range (Subtype.val : A → ℝ) = A := by ext; simp
    rw [rank,space,← e]
    have u : LinearIndependent ℚ (Subtype.val : A → ℝ) := h
    have t := finrank_span_eq_card u
    rw [m] at t
    exact t.symm
  let f := (Fintype.equivFinOfCardEq n).symm
  have w (i : Fin (rank H P)) : ∃ L : Link H P, L.gap = (f i).val := d (f i).property
  choose L a using w
  refine ⟨L,?_⟩
  unfold Storage.independent
  simp_rw [a]
  exact independent (h.comp f f.injective)

theorem projection (H P : Operator X) :
    ∃ π : ℝ →ₗ[ℚ] ℝ, (∀ x, π x ∈ space H P) ∧
      ∀ L : Link H P, π L.gap = L.gap := by
  let V := space H P
  obtain ⟨W,h⟩ := V.exists_isCompl
  refine ⟨V.subtype.comp (V.linearProjOfIsCompl W h),
    fun x => (V.linearProjOfIsCompl W h x).property,fun L => ?_⟩
  exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left h ⟨L.gap,link_mem L⟩)

end ClockNetwork.RankCost
