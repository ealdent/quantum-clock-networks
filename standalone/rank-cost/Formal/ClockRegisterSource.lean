import Formal.ClockSeparation
import Formal.ClockRegisterPhase
import Formal.ClockLadder

/-!
Share the d possible excitation counts with equal amplitudes.
Every term has the same total energy. The same vector is also
a sum over equal time readings in the two Fourier bases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

def shared (A B : Family (ZMod d) X) :=
  expand (togetherFamily A B).vec (fun _ => amp d)

variable (A B : Family (ZMod d) X)
theorem shared_unit : weight (shared A B) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,shared,Family.coordinates,dot_self]
  simp only [weight,amp_unit,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_one_div_cancel (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0)]

theorem basis_change (i j : ZMod d) :
    ∑ t, four t i * four (-t) j = if i = j then 1 else 0 := by
  have k (t : ZMod d) : four t i * four (-t) j =
      conj (four j t)*four i t := by
    rw [four_neg,four_flip t i,four_flip t j,mul_comm]
  simp only [k]
  change dot (four j) (four i) = _
  rw [four_orth]; simp only [eq_comm (a:=j)]

theorem time_decomposition :
    shared (direct A) (inverse B) = shared A B := by
  funext z
  change (∑ t, amp d * (expand A.vec (four t) z.1 * expand B.vec (four (-t)) z.2)) =
    ∑ i, amp d * (A.vec i z.1 * B.vec i z.2)
  have a (t : ZMod d) :
      amp d * (expand A.vec (four t) z.1 * expand B.vec (four (-t)) z.2) =
      ∑ i, ∑ j, (four t i * four (-t) j) * (amp d * (A.vec i z.1 * B.vec j z.2)) := by
    rw [expand,expand,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [a]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,basis_change,ite_mul,one_mul,zero_mul]
  simp

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
def prepared (P : Pair G δ) (d : ℕ) [NeZero d] :=
  shared (left P d) (right P d)

theorem balanced_energy (k : ZMod d) :
    Eigen (independentOp (copies G (Slots d))) (total d δ)
      ((togetherFamily (left P d) (right P d)).vec k) := by
  have h := pair_energy (copies G (Slots d)) _ _ _ _ (left_energy k P) (right_energy k P)
  rw [sub_add_cancel] at h
  exact h

theorem sharp :
    Eigen (independentOp (copies G (Slots d))) (total d δ) (prepared P d) :=
  constant_energy _ _ _ (fun k => balanced_energy P k) _

end ClockNetwork.Register
