import Formal.ClockResidentFixed

/-! Coordinates available to the notebook. Measure its decoded parity
bits in the sum/difference basis. Changing the basis on the *unseen*
lamps leaves all notebook tests unchanged. In these coordinates the
hidden output is exactly the intersection of two visible strings. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset StillGround ComplexConjugate
variable {n : ℕ}

def keep (a t : Mask n) : Mask n := fun i => a i && t i

def entry (t x : Bool) := (q:ℂ)*sign (t && x)
def H (t x : Mask n) := ∏ i, entry (t i) (x i)
def change (f : Mask n → ℂ) (t : Mask n) := ∑ x, H t x * f x

theorem dot (x y : Bool) :
    (∑ z : Bool, entry x z * entry y z) = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [entry,sign,scale]
  ring

theorem orthogonal (s t : Mask n) :
    (∑ x, H s x * H t x) = if s = t then 1 else 0 := by
  simp only [H,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i x => entry (s i) x * entry (t i) x)]
  simp only [dot]
  by_cases e : s = t
  · simp [e]
  · rw [if_neg e]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem symmetric (s t : Mask n) : H s t = H t s := by simp [H,entry,Bool.and_comm]

theorem adjoint (f g : Mask n → ℂ) : Law.inner (change f) g = Law.inner f (change g) := by
  simp only [Law.inner,change,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [symmetric y x]
  simp [H,entry,map_prod,mul_assoc,mul_left_comm]

theorem involution (f : Mask n → ℂ) : change (change f) = f := by
  funext t
  simp only [change,mul_sum,← mul_assoc]
  rw [sum_comm]
  have e (x : Mask n) : ∑ y, H t y * H y x = if t = x then 1 else 0 := by
    simp_rw [symmetric _ x]
    exact orthogonal _ _
  simp [← sum_mul,e]

theorem unchanged (f : Mask n → ℂ) : Law.mass (change f) = Law.mass f := by
  apply Complex.ofReal_injective
  rw [← Law.norm,← Law.norm,adjoint,involution]

theorem diagonal (a t x : Mask n) : H t (keep a x) = H (keep a t) x := by
  refine prod_congr rfl fun i _ => ?_
  simp [entry,keep,Bool.and_assoc,Bool.and_left_comm]

/-- Fix the two persistent words and the spare lamp. The column x
still ranges over every possible value of the real lamp word. -/
def component (a : Legal n) (l r y x p : Mask n) :=
  ray plain 1 (a.val,((x,y),l,r),fun i => (l i ^^ r i) ^^ p i)

theorem input [NeZero n] (a : Legal n) (l r y x p : Mask n) :
    component a l r y x p = if p = keep a.val x then 1 else 0 := by
  have e : (fun i => (l i ^^ r i) ^^ p i) = plain a.val ((x,y),l,r) ↔ p = keep a.val x := by
    simp [funext_iff,plain,see,world,ink,keep]
  simp only [component,ray,valid,a.property,true_and,e]

theorem visible [NeZero n] (a : Legal n) (l r y t x : Mask n) :
    change (component a l r y x) t = H (keep a.val t) x := by
  simp [change,input,mul_ite,diagonal]

theorem hidden [NeZero n] (a : Legal n) (l r y t s : Mask n) :
    change (fun x => change (component a l r y x) t) s =
      if s = keep a.val t then 1 else 0 := by
  simp only [visible]
  exact orthogonal _ _

end ClockNetwork.Resident.Ring.Label
