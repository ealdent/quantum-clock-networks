import Formal.ClockLampFrameCollect

/-!
Compress arbitrary finite groups one coordinate at a time.
Only correlations within each group have to vanish at this
stage. All the displayed sums are preserved sample by sample.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (w : I → ℂ) (g : I → J)

theorem groups (s : Finset I) :
    ∃ (A : Type) (_ : Fintype A) (p : Pattern A I) (c : J → ℂ),
      Fintype.card A ≤ 2^s.card ∧ Combines w g s p c ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i = g j → p.corr i j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    let p : Pattern Unit I := ⟨⟨fun _ => 1,fun _ => zero_lt_one,by simp⟩,
      fun _ _ => 1,fun _ _ => map_one _⟩
    exact ⟨Unit,inferInstance,p,fun _ => 0,by simp,by simp [Combines],by simp⟩
  | @insert i s e ih =>
    obtain ⟨A,_,p,c,d,j,h⟩ := ih
    obtain ⟨a,b,z,f,k,l,m⟩ := LampFrame.split (w i) (c (g i))
    refine ⟨A × Bool,inferInstance,insertPhase g i p f k,Function.update c (g i) z,
      ?_,collected g i p f k w s c e j m,?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,card_insert_of_notMem e,pow_succ]
      exact Nat.mul_le_mul_right _ d
    intro x u y v n t
    rcases mem_insert.mp u with rfl|u
    · exact incoming _ _ _ _ _ _ n.symm t.symm l
    rcases mem_insert.mp v with rfl|v
    · rw [Pattern.flip,incoming _ _ _ _ _ _ n t l,map_zero]
    exact preserve _ _ _ _ _ (ne_of_mem_of_not_mem u e) (ne_of_mem_of_not_mem v e)
      (h x u y v n t)

end ClockNetwork.LampFrame
