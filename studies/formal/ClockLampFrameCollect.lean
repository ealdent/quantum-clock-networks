import Formal.ClockLampFrameInsert

/-!
After each insertion, the sum within every phase group is
still constant on every sample. Test this by pairing the
group sums with an arbitrary vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (g : I → J) (i : I) (p : Pattern A I) {a b : Bool → ℂ}
variable (ha : ∀ k, Complex.normSq (a k) = 1) (hb : ∀ k, Complex.normSq (b k) = 1)
variable (w : I → ℂ) (s : Finset I) (c : J → ℂ)

def Combines (w : I → ℂ) (g : I → J) (s : Finset I) (p : Pattern A I) (c : J → ℂ) :=
  ∀ k (f : J → ℂ), (∑ j ∈ s, w j*p.z k j*f (g j)) = ∑ j, c j*f j

theorem collected (e : i ∉ s) (h : Combines w g s p c) {z : ℂ}
    (m : ∀ t, w i*a t + c (g i)*b t = z) :
    Combines w g (insert i s) (insertPhase g i p ha hb) (Function.update c (g i) z) := by
  intro k f
  let d (j : J) := turn g i b k.2 j * f j
  have r : (∑ j ∈ s, w j*(insertPhase g i p ha hb).z k j*f (g j)) = ∑ j, c j*d j := by
    rw [← h k.1 d]
    refine sum_congr rfl fun j u => ?_
    have n : j ≠ i := ne_of_mem_of_not_mem u e
    simp only [insertPhase,if_neg n,d]
    ring
  rw [sum_insert e,r,← add_sum_erase _ _ (mem_univ (g i)),
    ← add_sum_erase _ (fun j => Function.update c (g i) z j * f j) (mem_univ (g i)),← add_assoc]
  congr 1
  · simp [insertPhase,d,turn,← m k.2]
    ring
  apply sum_congr rfl
  intro j y
  have n := (mem_erase.mp y).1
  simp [d,turn,n]

end ClockNetwork.LampFrame
