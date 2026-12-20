import Formal.ClockSparseCycleWeight

/-!
An opposite pair on a three-cycle sums to zero on every coset. For a four-cycle its square exchanges the pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

variable {J : Type} [Group J] {p q l : J} {x : J → ℂ} {S : ℝ}

theorem two (h : Sparse x p q S) (a : l*p=q) (b : l*q=p) :
    ∀ k, x k + x (l*k) = 0 := by
  intro k
  by_cases s : k=p
  · rw [s,a,h.cancel,add_neg_cancel]
  by_cases t : k=q
  · rw [t,b,h.cancel,neg_add_cancel]
  rw [h.support _ s t,h.support _ (by rw [← b]; exact fun e => t (mul_left_cancel e))
    (by rw [← a]; exact fun e => s (mul_left_cancel e)),zero_add]

theorem three (h : Sparse x p q S) (a : 1 ≠ p) (b : 1 ≠ q) (e : p*p=q)
    (f : p*q=1) : ∀ k, x k + x (p*k) + x (q*k) = 0 := by
  have c : q*p=1 := by rw [← e,mul_assoc,e,f]
  have d : q*q=p := by rw [← e,← mul_assoc,e,c,one_mul]
  have z := h.support _ a b
  intro k
  by_cases g : k=1
  · rw [g,z,mul_one,mul_one,h.cancel,zero_add,add_neg_cancel]
  by_cases s : k=p
  · rw [s,e,c,h.cancel,z,add_neg_cancel,zero_add]
  by_cases t : k=q
  · rw [t,f,d,h.cancel,z,add_zero,neg_add_cancel]
  have u : p*k ≠ p := fun y => g (mul_left_cancel (y.trans (mul_one p).symm))
  have v : p*k ≠ q := fun y => s (mul_left_cancel (y.trans e.symm))
  have w : q*k ≠ p := fun y => t (mul_left_cancel (y.trans d.symm))
  have r : q*k ≠ q := fun y => g (mul_left_cancel (y.trans (mul_one q).symm))
  rw [h.support _ s t,h.support _ u v,h.support _ w r,zero_add,zero_add]

end ClockNetwork.SparseCycle
