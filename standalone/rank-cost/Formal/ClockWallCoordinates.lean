import Formal.ClockFiber

/-!
Index a single wall by its position and preceding color. In these
coordinates the only couplings between distinct pairs are simultaneous
unit steps of both indices. The rest of the product basis is invariant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

abbrev Index (n q : ℕ) := ZMod n × ZMod q
abbrev Input (n : ℕ) := ZMod n → Bool
variable {B : Type}
def atIndex (r : Index n q) (x : Word (graph n) B) : Space n q B :=
  put r.2 (r.1,x)

def adjacent (r s : Index n q) := s = r-1 ∨ s = r+1

omit [Fact (2 < n)] [NeZero q] in
theorem across {i : ZMod n} {a b : Paint n q} (h : Slide i a b) :
    Single a ↔ Single b := by
  constructor
  · rintro ⟨t,k⟩
    have d := mem_walls.mpr h.old
    rw [k,mem_singleton] at d
    subst t
    exact ⟨_,h.exact.mp k⟩
  rintro ⟨t,k⟩
  have d := mem_walls.mpr h.new
  rw [k,mem_singleton] at d
  subst t
  exact ⟨_,h.exact.mpr k⟩

omit [NeZero q] in
theorem Bond.single {f : Policy (graph n) B} {v w : Space n q B} (h : Bond f v w) :
    Single v.1 ↔ Single w.1 := by
  rcases h with ⟨k,_⟩|⟨_,i,k,_⟩
  · rw [k]
  exact k.elim across (fun g => (across g).symm)

variable (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem texture_inj {r s : Index n q}
    (h : texture r.1 r.2 = texture s.1 s.2) : r = s := by
  have m := congrArg walls h
  rw [one _ _ e,one _ _ e,singleton_inj] at m
  have a := congrFun h s.1
  rw [← m, color,m,color] at a
  exact Prod.ext m a

omit [NeZero q] in
theorem step_iff (i : ZMod n) (r s : Index n q) :
    Slide i (texture r.1 r.2) (texture s.1 s.2) ↔ i = r.1 ∧ s = r+1 := by
  constructor
  · intro k
    have a := mem_walls.mpr k.old
    have b := mem_walls.mpr k.new
    rw [one _ _ e,mem_singleton] at a b
    subst i
    have t := not_not.mp k.gone
    rw [← k.keep _ (next_ne _), color, b, color] at t
    exact ⟨rfl,Prod.ext b.symm t⟩
  rintro ⟨rfl,rfl⟩
  exact turn_color _ _ e

variable (f : Policy (graph n) B)

omit [NeZero q] in
theorem coordinates (r s : Index n q) (x y : Word (graph n) B) :
    Bond f (atIndex r x) (atIndex s y) ↔
      (r = s ∧ arm f r.1 x y) ∨
      (adjacent r s ∧ x = y ∧ x r.1 = none ∧ x s.1 = none) := by
  have a : texture r.1 r.2 = texture s.1 s.2 ↔ r = s :=
    ⟨texture_inj e,by rintro rfl; rfl⟩
  have b : arm f r.1 x y ↔ ∃ i, Turn f r.1 i x y ∨ Turn f r.1 i y x := by
    simp [arm,Link]
  simp only [Bond,atIndex,put,a,write_eq (one _ _ e),step_iff e,b]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨u,i,⟨rfl,w⟩|⟨rfl,w⟩,p,d⟩
    · subst s; exact ⟨Or.inr rfl,u,p,d⟩
    subst r; exact ⟨Or.inl (add_sub_cancel_right ..).symm,u,d,p⟩
  rintro ⟨k,u,p,d⟩
  rcases k with k|k
  · have g := eq_sub_iff_add_eq.mp k
    subst r
    exact ⟨u,s.1,Or.inr ⟨rfl,rfl⟩,d,p⟩
  subst s
  exact ⟨u,r.1,Or.inl ⟨rfl,rfl⟩,p,d⟩

end ClockNetwork.Wall
