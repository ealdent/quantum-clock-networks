import Formal.ClockPortCutOrder

/-!
Adjacent opposite signs force distinct interior roots on the lower half of the interval. Their reflections give the extra two ports per change.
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
variable {l : List ℝ}

theorem crossing (w : Witness n P) (a : minor x < minor y) (e : side x ≠ side y)
    (r : 0 < P.eval x) (s : 0 < P.eval y) :
    ∃ z ∈ Set.Ioo (minor x) (minor y), P.eval z = 0 := by
  have b := lower_sign w r
  have c := lower_sign w s
  have d : side x * P.eval (minor y) < 0 := by
    rw [opposite e,neg_mul]
    exact neg_neg_of_pos c
  have k : Continuous (fun u => side x * P.eval u) := continuous_const.mul P.continuous
  obtain ⟨z,h,q⟩ := intermediate_value_Ioo' a.le k.continuousOn ⟨d,b⟩
  exact ⟨z,h,(mul_eq_zero.mp q).resolve_left (left_ne_zero_of_mul b.ne')⟩

theorem roots (w : Witness n P) (d : Ordered (x::l)) (g : ∀ u ∈ x::l, 0 < P.eval u) :
    ∃ s : Finset ℝ, s.card = changes x l ∧
      ∀ z ∈ s, minor x < z ∧ z < 1/2 ∧ P.eval z = 0 := by
  induction l generalizing x with
  | nil => exact ⟨∅,by simp [changes],by simp⟩
  | cons y l ih =>
    obtain ⟨_,a,k⟩ := tail d
    obtain ⟨s,b,v⟩ := ih k (fun u r => g u (List.mem_cons_of_mem _ r))
    have j (u : ℝ) (r : u ∈ s) : minor x < u ∧ u < 1/2 ∧ P.eval u = 0 :=
      ⟨a.trans (v _ r).1,(v _ r).2⟩
    by_cases c : side x = side y
    · exact ⟨s,by simp [changes,c,b],j⟩
    obtain ⟨z,h,o⟩ := crossing w a c (g x (by simp)) (g y (by simp))
    have m : z ∉ s := fun r => h.2.not_ge (v z r).1.le
    refine ⟨insert z s,by rw [card_insert_of_notMem m,changes,if_neg c,b,add_comm],?_⟩
    intro u r
    rcases mem_insert.mp r with rfl|q
    · exact ⟨h.1,h.2.trans (k.1 _ (by simp)).2,o⟩
    exact j u q

theorem required (w : Witness n P) (d : Ordered (x::l)) (g : ∀ u ∈ x::l, 0 < P.eval u) :
    2*changes x l+3 ≤ n := by
  have a := d.1 x (by simp)
  have b : P ≠ 0 := by
    intro e
    have r := g x (by simp)
    simp [e] at r
  obtain ⟨s,k,u⟩ := roots w d g
  have j : s ⊆ low P := by
    intro z q
    obtain ⟨v,i,m⟩ := u z q
    exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots b).mpr m),a.1.trans v,i⟩
  have h := root_count w b
  have r := card_le_card j
  omega

end ClockNetwork.PortCut
