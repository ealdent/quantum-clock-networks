import Formal.ClockPortPolyBias

/-!
A detector with pointwise strict advantage enforces a sign constraint on a real polynomial of degree bounded by the number of ports. The polynomial is odd about half population and vanishes at both pure levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}
variable {d : I → ℝ} {t : ℝ} {M : Operator (I → Lab)}
open CycleProbe (changeBasis)

structure Witness (n : ℕ) (P : ℝ[X]) : Prop where
  degree : P.natDegree ≤ n
  reverse : ∀ p, P.eval (1-p) = -P.eval p
  zero : P.eval 0 = 0

variable {P : ℝ[X]}

theorem Witness.endpoints (w : Witness n P) : P.eval (1/2) = 0 ∧ P.eval 1 = 0 := by
  have m := w.reverse (1/2)
  have r := w.reverse 0
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at m
  rw [sub_zero,w.zero,neg_zero] at r
  exact ⟨by linarith,r⟩

def odd (Q : ℝ[X]) := Q - Q.comp (1-X)

theorem value (Q : ℝ[X]) (p : ℝ) : (odd Q).eval p = Q.eval p - Q.eval (1-p) := by
  rw [odd,eval_sub,eval_comp,eval_sub,eval_one,eval_X]

theorem witness (d : I → ℝ) (M : Operator (I → Lab)) :
    ∃ P : ℝ[X], Witness (Fintype.card I) P ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, Wins d M p → 0 < P.eval p := by
  obtain ⟨Q,b,r⟩ := population d M
  refine ⟨odd Q,⟨?_,?_,?_⟩,?_⟩
  · apply (natDegree_sub_le _ _).trans
    refine max_le b ?_
    rw [natDegree_comp]
    have s : (1-X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left Q.natDegree s).trans (by simpa using b)
  · intro p
    rw [value,value,sub_sub_cancel,neg_sub]
  · rw [value,sub_zero,r 0 (by norm_num),r 1 (by norm_num),
      edges d M (Or.inl rfl),edges d M (Or.inr rfl),sub_zero]
  intro p h g
  have v : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  rw [value,r p h,r (1-p) v]
  exact sub_pos.mpr ((swapped g h).trans (live g))

end ClockNetwork.PortPoly
