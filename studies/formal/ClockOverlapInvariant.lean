import Formal.ClockOverlapLocal
import Mathlib.Tactic.FinCases

/-! Classify all quantities preserved by the allowed contacts, including
ones with values in an arbitrary set. No identity labels are supplied. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident.Ring (Mask ahead back)
variable {n : ℕ} {X : Type}

def Invariant (R : Fin n → Word n → Word n → Prop) (f : Word n → X) :=
  ∀ i x y, R i x y → f x = f y

theorem free (f : Mask n → X) (k : ∀ i x, f (StillGround.flip i x) = f x)
    (x y : Mask n) : f x = f y := by
  classical
  let t (w) : ℂ := if f w = f y then 1 else 0
  have e := StillGround.invariant_outside (fun _ => True) t (fun i _ w => by
    simp [t,k]) x y (by simp)
  simpa [t] using e

theorem outside (h : 3 ≤ n) (i : Fin n) : back i ≠ ahead i := by
  simp only [back,ahead,ne_eq,Fin.ext_iff]
  split_ifs <;> omega

def sample (b : Bool) (g : Mask n) : Word n :=
  ⟨Book.blank false,b,g,Book.blank false,Book.blank false⟩

theorem single_class (h : 2 ≤ n) (f : Word n → X) :
    Invariant One f ↔ ∃ d : Bool → Mask n → X, ∀ x, f x = d x.bit x.field := by
  constructor
  · intro k
    refine ⟨fun b g => f (sample b g),?_⟩
    rintro ⟨a,b,g,l,r⟩
    have flag i t : f ⟨StillGround.flip i t,b,g,l,r⟩ = f ⟨t,b,g,l,r⟩ := by
      apply k i
      simp [one_iff h,StillGround.flip]
    have L (v) i u : f ⟨v,b,g,StillGround.flip i u,r⟩ = f ⟨v,b,g,u,r⟩ := by
      apply k i
      simp [one_iff h,StillGround.flip]
    have R (v) i u :
        f ⟨v,b,g,Book.blank false,StillGround.flip i u⟩ = f ⟨v,b,g,Book.blank false,u⟩ := by
      apply k i
      simp [one_iff h,StillGround.flip]
    let c : Mask n := Book.blank false
    exact (free (fun v => f ⟨v,b,g,l,r⟩) flag a c).trans <|
      (free (fun u => f ⟨c,b,g,u,r⟩) (L c) l (Book.blank false)).trans
        (free (fun u => f ⟨c,b,g,Book.blank false,u⟩) (R c) r (Book.blank false))
  · rintro ⟨d,t⟩ i x y e
    obtain ⟨b,g,_⟩ := (one_iff h i x y).mp e
    rw [t,t y,b,g]

theorem pair_class (h : 3 ≤ n) (f : Word n → X) :
    Invariant Two f ↔ ∃ d : Bool → X, ∀ x, f x = d x.bit := by
  have hn : 2 ≤ n := by omega
  constructor
  · intro k
    obtain ⟨d,t⟩ := (single_class hn f).mp (fun i x y r => k i x y (fun j a _ => r j a))
    refine ⟨fun b => d b (Book.blank false),fun x => ?_⟩
    rw [t]
    refine free (d x.bit) (fun i u => ?_) _ _
    let y := sample x.bit u
    have e := k _ _ _ (pair_changes hn y i).1
    rw [t,t {y with field := StillGround.flip i y.field}] at e
    exact e.symm
  · rintro ⟨d,t⟩ i x y e
    have b := (cell_iff _ _ _).mp (e (back i) (Resident.Ring.sep hn i).1 (outside h i))
    rw [t,t y,b.2.1]

/-- Two adjacent cells exhaust a two-cell ring. -/
theorem whole (f : Word 2 → X) (k : Invariant Two f) (x y : Word 2) : f x = f y :=
  k 0 x y (by intro i; fin_cases i <;> simp [ahead])

end ClockNetwork.Overlap.Wire
