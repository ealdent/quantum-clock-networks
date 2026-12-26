import Formal.ClockInterveneEvidenceBound

/-! Even when distributions are separated, one stationary source assigns positive probability to every possible finite event. The source and independently pinched meters use the original Hilbert spaces. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
variable [Fintype A] [Fintype B]
variable {R S : Table A} {τ : Table B} {H : A → ℝ} {K : B → ℝ}

def levels (H : A → ℝ) := (univ.image H).card

theorem nonempty (s : State R) : Nonempty A := by
  by_contra y
  haveI := not_nonempty_iff.mp y
  have g := s.one
  simp [total] at g

theorem finite (s : State R) (H : A → ℝ) :
    covers R (cut H R) (levels H) := by
  letI := nonempty s
  let L := ↥(univ.image H)
  let a : A → L := fun i => ⟨H i,mem_image_of_mem H (mem_univ _)⟩
  have h : 0 < (levels H:ℝ) := by
    exact_mod_cast card_pos.mpr (univ_nonempty.image H)
  have t : Fintype.card L = levels H := Fintype.card_coe _
  have z : (∑ _ : L, (levels H:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,t,nsmul_eq_mul,mul_inv_cancel₀ h.ne']
  have f := more s.gram a (fun _ => h) z
  have b : majorant a (fun _ => (levels H:ℝ)) R = boost (levels H) (cut H R) := by
    funext i j
    have e : a i = a j ↔ H i = H j := ⟨fun u => congrArg Subtype.val u,fun z => Subtype.ext z⟩
    by_cases g : H i = H j <;> simp [majorant,e,diagOne,boost,cut,g]
  rwa [b] at f

omit [Fintype A] [Fintype B] in
theorem split (v : Invariant H S) (K : B → ℝ) (τ : Table B) :
    tensor S (cut K τ) = cut (sumLaw H K) (tensor S τ) := by
  funext ⟨i,x⟩ ⟨j,y⟩
  by_cases g : H i = H j
  · simp [tensor,withProgram,sumLaw,cut,g,mul_ite]
  simp [tensor,withProgram,cut,v i j g]

theorem separate {c : ℝ} (v : Invariant H S) (b : covers R S c) (u : State τ)
    {E : Table (A × B)} (p : Positive E) (f : Invariant (sumLaw H K) E) :
    (weight (tensor R τ) E).re ≤ c * (weight (tensor S (cut K τ)) E).re := by
  rw [split v,invariant_read f]
  exact event (independent b u.gram) p

/-- The same stationary clock and meter sources work simultaneously for
every positive event that respects the additive energy law. -/
theorem possible (s : State R) (u : State τ) (H : A → ℝ) (K : B → ℝ) :
    State (cut H R) ∧ Invariant H (cut H R) ∧ State (cut K τ) ∧ Invariant K (cut K τ) ∧
    Independent (tensor (cut H R) (cut K τ)) ∧
    ∀ E, Positive E → Invariant (sumLaw H K) E →
      0 < (weight (tensor R τ) E).re → 0 < (weight (tensor (cut H R) (cut K τ)) E).re := by
  refine ⟨cut_state _ s,Sector.fixed _ _,cut_state _ u,Sector.fixed _ _,
    prepared (cut_state _ s) (cut_state _ u),?_⟩
  intro E p h a
  have g := a.trans_le (separate (Sector.fixed _ _) (finite s H) u p h)
  exact pos_of_mul_pos_right g (by positivity)
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
