import Formal.ClockPortReadUniform

/-!
Every root strictly between zero and half forces a second root above half. The three boundary roots are separate from all such pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortCut
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}

def low (P : ℝ[X]) := P.roots.toFinset.filter (fun r => 0 < r ∧ r < 1/2)

theorem root_count (w : Witness n P) (g : P ≠ 0) :
    2 * (low P).card + 3 ≤ n := by
  let l := low P
  let r (x : ℝ) := 1-x
  let h := l.image r
  have a (x : ℝ) (b : x ∈ l) : x ∈ P.roots.toFinset ∧ 0 < x ∧ x < 1/2 := mem_filter.mp b
  have b (x : ℝ) (u : x ∈ h) : x ∈ P.roots.toFinset ∧ 1/2 < x ∧ x < 1 := by
    obtain ⟨z,k,rfl⟩ := mem_image.mp u
    obtain ⟨d,e,f⟩ := a z k
    rw [Multiset.mem_toFinset,mem_roots g,IsRoot] at d
    simp only [r,Multiset.mem_toFinset,mem_roots g,IsRoot,w.reverse,d,neg_zero]
    exact ⟨trivial,by linarith,by linarith⟩
  have c : h.card = l.card := card_image_of_injOn
    (show Set.InjOn r ↑l from fun _ _ _ _ u => sub_right_injective u)
  have d : Disjoint l h := disjoint_left.mpr fun x p q =>
    (a x p).2.2.not_ge (b x q).2.1.le
  let K : Finset ℝ := {0,1/2,1}
  have e (x : ℝ) (u : x ∈ K) : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots g,IsRoot]
    simp only [K,mem_insert,mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact w.zero
    · exact w.endpoints.1
    exact w.endpoints.2
  have f : Disjoint (l ∪ h) K := by
    apply disjoint_left.mpr
    intro x p q
    simp only [K,mem_insert,mem_singleton] at q
    rcases mem_union.mp p with u|u
    · obtain ⟨_,j,k⟩ := a x u
      rcases q with rfl|rfl|rfl <;> linarith
    obtain ⟨_,j,k⟩ := b x u
    rcases q with rfl|rfl|rfl <;> linarith
  have z : (l ∪ h) ∪ K ⊆ P.roots.toFinset := union_subset
    (union_subset (fun _ u => (a _ u).1) (fun _ u => (b _ u).1)) (fun _ => e _)
  have u := (card_le_card z).trans (P.roots.toFinset_card_le.trans
    ((card_roots' P).trans w.degree))
  have j : K.card = 3 := by norm_num [K]
  rw [card_union_of_disjoint f,card_union_of_disjoint d,c,j,← two_mul] at u
  exact u

end ClockNetwork.PortCut
