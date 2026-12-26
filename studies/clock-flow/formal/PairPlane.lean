import ClockFlow.PairMatch

/-! Matrices acting only on a specified pair of word coordinates. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Cells Rungs
variable {I : Type*} [DecidableEq I]

def plane (a b : I) (U : Qubit) : Local I := Matrix.of fun i j =>
  if i=a then (if a=j then U false false else 0) + (if b=j then U false true else 0)
  else if i=b then (if a=j then U true false else 0) + (if b=j then U true true else 0)
  else if i=j then 1 else 0

variable [Fintype I]

theorem plane_row (a b : I) (U : Qubit) (v : I → ℂ) (i : I) :
    (plane a b U *ᵥ v) i =
      if i=a then U false false * v a + U false true * v b
      else if i=b then U true false * v a + U true true * v b else v i := by
  unfold plane mulVec dotProduct
  by_cases h : i=a
  · simp [h,add_mul,ite_mul,sum_add_distrib]
  by_cases d : i=b
  · simp [d,show b≠a from d ▸ h,add_mul,ite_mul,sum_add_distrib]
  simp [d,h,ite_mul]

variable {n : ℕ} {E : Links n}

theorem plane_toggle {s t : Word n} (h : s≠t) :
    plane s t toggle = pull (Equiv.swap s t) := by
  apply operator_ext
  intro v w
  rw [plane_row,pull_row]
  by_cases a : w=s
  · subst w; simp [toggle]
  by_cases b : w=t
  · subst w; simp [toggle,Ne.symm h]
  simp [a,b,Equiv.swap_apply_of_ne_of_ne a b]

theorem permute_plane (s t : Word n) (U : Qubit)
    (e : Word n → Word n) (q : Function.Involutive e) :
    pull e * plane s t U * pull e = plane (e s) (e t) U := by
  apply operator_ext
  intro v w
  have h (p : Word n) : e w=p ↔ w=e p := by
    constructor
    · intro g; rw [← g,q w]
    intro g; rw [g,q p]
  rw [← mulVec_mulVec,← mulVec_mulVec,pull_row,plane_row,plane_row]
  simp only [pull_row,h,q _]

def Freely (E : Links n) (s t : Word n) :=
  ∀ U : Qubit, Reversible U → Joint E (plane s t U)

def Linked (E : Links n) (s t : Word n) := s=t ∨ Freely E s t

variable {s t r : Word n}

theorem Freely.swap (f : Freely E s t) (h : s≠t) : Joint E (pull (Equiv.swap s t)) := by
  rw [← plane_toggle h]
  exact f _ toggle_rev

theorem Linked.symm (u : Linked E s t) : Linked E t s := by
  by_cases h : s=t
  · exact Or.inl h.symm
  have f := u.resolve_left h
  have a := f.swap h
  right
  intro U b
  have w := (a.mul (f U b)).mul a
  rw [permute_plane s t U (Equiv.swap s t) (fun p => by simp),
    Equiv.swap_apply_left,Equiv.swap_apply_right] at w
  exact w

theorem Linked.trans (u : Linked E s t) (v : Linked E t r) : Linked E s r := by
  by_cases c : s=r
  · exact Or.inl c
  by_cases d : s=t
  · exact d.symm ▸ v
  by_cases g : t=r
  · exact g ▸ u
  have a := (u.resolve_left d).swap d
  right
  intro U y
  have w := (a.mul ((v.resolve_left g) U y)).mul a
  rw [permute_plane t r U (Equiv.swap s t) (fun p => by simp),Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm c) (Ne.symm g)] at w
  exact w

end ClockFlow.TwoSite
