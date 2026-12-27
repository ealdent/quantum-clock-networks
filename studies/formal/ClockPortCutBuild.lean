import Formal.ClockPortCutRoots
import Formal.ClockPortCutFactors

/-!
Insert one quadratic factor in each interval where the preferred side changes.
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

theorem build (d : Ordered (x::l)) :
    ∃ P : ℝ[X], Witness (2*changes x l+3) P ∧ (∀ u ∈ x::l, 0 < P.eval u) ∧
      ∀ t : ℝ, 0 < t → t ≤ minor x → 0 < side x * P.eval t := by
  induction l generalizing x with
  | nil =>
    have h := d.1 x (by simp)
    refine ⟨base x,by simpa [changes] using initial x,?_,fun t g k => first x ⟨g,k.trans_lt h.2⟩⟩
    intro u g
    rw [List.mem_singleton.mp g,fold (initial x) x]
    exact first x h
  | cons y l ih =>
    obtain ⟨a,b,k⟩ := tail d
    obtain ⟨P,w,g,j⟩ := ih k
    by_cases e : side x = side y
    · refine ⟨P,by simpa [changes,e] using w,?_,fun t h r => by rw [e];exact j t h (r.trans b.le)⟩
      intro z u
      rcases List.mem_cons.mp u with h|q
      · subst z
        rw [fold w x,e]
        exact j _ a.1 b.le
      exact g z q
    obtain ⟨t,r,s⟩ := exists_between b
    have v := PortCut.step w t
    have f : ∀ u, 0 < u → u ≤ minor x → 0 < side x * (crossAt t P).eval u := by
      intro u h p
      have z := sub_neg.mpr (mono (p.trans_lt r) (s.trans (k.1 y (by simp)).2))
      rw [value,mul_left_comm,opposite e,neg_mul]
      exact mul_pos_of_neg_of_neg z (neg_neg_of_pos (j u h (p.trans b.le)))
    have hdeg : 2*changes x (y::l)+3 = 2+(2*changes y l+3) := by
      rw [changes,if_neg e]
      omega
    rw [hdeg]
    refine ⟨crossAt t P,v,?_,f⟩
    intro z u
    rcases List.mem_cons.mp u with h|q
    · subst z
      rw [fold v x]
      exact f _ a.1 le_rfl
    have t' : t < minor z := by
      rcases List.mem_cons.mp q with u|u
      · subst z
        exact s
      exact s.trans ((List.pairwise_cons.mp k.2).1 z u)
    rw [value,level z]
    exact mul_pos (sub_pos.mpr (mono t' (k.1 z q).2)) (g z q)

end ClockNetwork.PortCut
