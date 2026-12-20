import Formal.ClockPortSetCut

/-!
Realize one entire run at a time. The construction descends in a natural-number bound on changes and applies to arbitrary, possibly nonclosed sets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortSet
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}
open PortCut (minor side Active Ordered changes candidates)
variable {T : Set ℝ} {k : ℕ} {z : ℝ}

def Covers (S : Set ℝ) (k : ℕ) (P : ℝ[X]) :=
  Witness (2*k+3) P ∧ (∀ x ∈ S, 0 < P.eval x) ∧
    ∀ x ∈ lead S, ∀ t : ℝ, 0 < t → t ≤ minor x → 0 < side x * P.eval t

theorem prepend (d : Separated S) (h : (lead (rest S)).Nonempty)
    (a : t < 1/2) (i : ∀ x ∈ lead S, minor x < t) (j : ∀ y ∈ rest S, t < minor y)
    (g : Covers (rest S) k P) : Covers S (k+1) (PortCut.crossAt t P) := by
  obtain ⟨y,b⟩ := h
  obtain ⟨w,u,v⟩ := g
  have r := PortCut.step w t
  have f (x : ℝ) (e : x ∈ lead S) (p : ℝ) (q : 0 < p) (l : p ≤ minor x) :
      0 < side x * (PortCut.crossAt t P).eval p := by
    have z := sub_neg.mpr (PortCut.mono (l.trans_lt (i x e)) a)
    rw [PortCut.value,mul_left_comm,PortCut.opposite (heads d e b),neg_mul]
    exact mul_pos_of_neg_of_neg z (neg_neg_of_pos (v y b p q (l.trans (before e b.1).le)))
  refine ⟨by rw [show 2*(k+1)+3 = 2+(2*k+3) by omega];exact r,?_,f⟩
  intro x s
  by_cases e : x ∈ lead S
  · rw [PortCut.fold r x]
    exact f x e _ (d.active s).1 le_rfl
  have l : x ∈ rest S := ⟨s,e⟩
  rw [PortCut.value,PortCut.level x]
  exact mul_pos (sub_pos.mpr (PortCut.mono (j x l) (d.active s).2)) (u x l)

theorem build (d : Separated S) (e : S.Nonempty) (c : Bound S k) :
    ∃ P : ℝ[X], Covers S k P := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    obtain ⟨x,a⟩ := initial d e c
    by_cases r : (rest S).Nonempty
    · obtain ⟨p,q⟩ := decrease d a c r
      have u := d.subset (show rest S ⊆ S from fun _ b => b.1)
      obtain ⟨P,g⟩ := ih (k-1) (by omega) u r q
      obtain ⟨t,h,i,j⟩ := cut d ⟨x,a⟩ r
      exact ⟨PortCut.crossAt t P,by
        simpa only [Nat.sub_add_cancel p] using prepend d (initial u r q) h i j g⟩
    have f (y : ℝ) (b : y ∈ lead S) (t : ℝ) (g : 0 < t) (u : t ≤ minor y) :
        0 < side y * (PortCut.base x).eval t := by
      rw [same b a]
      exact PortCut.first x ⟨g,u.trans_lt (d.active b.1).2⟩
    refine ⟨PortCut.base x,(PortCut.initial x).raise (by omega),?_,f⟩
    intro y b
    have j : y ∈ lead S := by
      by_contra p
      exact r ⟨y,b,p⟩
    rw [PortCut.fold (PortCut.initial x) y]
    exact f y j _ (d.active b).1 le_rfl

end ClockNetwork.PortSet
