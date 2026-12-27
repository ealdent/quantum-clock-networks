import Formal.ClockOverlapOneNumber

/-! One bit from each bank, even if it summarizes the entire bank,
is insufficient. The joint law of the two bits contributes only one
extra number given the two bank marginals. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

def both (a b : V → Bool) (i j : V) := (a i,b j)

theorem first_bit (a b : V → Bool) (K : Table V) (x : Bool) :
    event (both a b) K (x,true) + event (both a b) K (x,false) =
    ∑ i, if a i = x then row K i else 0 := by
  rw [event,event,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  by_cases u : a i = x
  · rw [if_pos u,row]
    exact sum_congr rfl fun j _ => by cases m : b j <;> simp [both,u,m]
  · simp [both,u]

theorem second_bit (a b : V → Bool) (K : Table V) (y : Bool) :
    event (both a b) K (true,y) + event (both a b) K (false,y) =
    ∑ j, if b j = y then (∑ i, K i j) else 0 := by
  conv_lhs =>
    lhs; unfold event; rw [sum_comm]
  conv_lhs =>
    rhs; unfold event; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  by_cases u : b j = y
  · rw [if_pos u]
    exact sum_congr rfl fun i _ => by cases m : a i <;> simp [both,u,m]
  · simp [both,u]

theorem one_extra {e : V ≃ V} {B K : Table V} (s : Same e B K) (a b : V → Bool)
    (z : event (both a b) K (true,true) = event (both a b) B (true,true)) :
    event (both a b) K = event (both a b) B := by
  have u (x) := first_bit a b K x
  have v := second_bit a b K true
  simp only [s.last] at v
  have r (x) : event (both a b) K (x,true) + event (both a b) K (x,false) =
      event (both a b) B (x,true) + event (both a b) B (x,false) := by
    rw [u,first_bit]
    simp only [s.first]
  rw [← second_bit a b B true] at v
  funext p
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> linarith [r true,r false]

open Resident.Ring (Legal)
open Resident.Ring.Panel (shift)

theorem insufficient {n : ℕ} [NeZero n] (h : 2 ≤ n) (a b : Legal n → Bool) :
    ∃ B K, Nonneg B ∧ Nonneg K ∧ Same shift B K ∧ K ≠ B ∧
      event (both a b) K = event (both a b) B := by
  let f : Table (Legal n) := fun i j => if both a b i j = (true,true) then 1 else 0
  have t (K) : average f K = event (both a b) K (true,true) := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold f; split <;> simp
  obtain ⟨p,u,v,r,w⟩ := one_number h f
  rw [t,t] at w
  exact ⟨_,_,valid (p := 0) (by simp),valid u,r,v,one_extra r a b w⟩

end ClockNetwork.Overlap.Network
