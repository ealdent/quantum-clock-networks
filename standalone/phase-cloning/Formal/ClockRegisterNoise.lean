import Formal.ClockEnergyCopy

/-!
If the paired energy count leaks with probability 1−b, the
equal-label probability and the energy-compatible coherence
test both have the value b+(1−b)/d.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (b : ℝ) (t j : ZMod d)

def matchRate (b : ℝ) (d : ℕ) := b+(1-b)/d
def noisyTable (b : ℝ) (A B : Family (ZMod d) X) (t j : ZMod d) :=
  b * ((inverse B).detector.outcome j
    ((direct A).detector.post t (Function.curry (shared A B)))).re +
  (1-b) * (∑ k, (inverse B).detector.outcome j
    ((direct A).detector.post t (Function.curry (lottery A B k)))).re

theorem noise_law :
    noisyTable b A B t j = b*(if t = j then 1/(d:ℝ) else 0)+(1-b)/(d:ℝ)^2 := by
  rw [noisyTable,joint_table,flat_table]
  have h : (1/(d:ℂ)^2).re = 1/(d:ℝ)^2 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [h]
  split
  · rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
    ring
  rw [Complex.zero_re]; ring

theorem match_probability :
    ∑ i, noisyTable b A B i i = matchRate b d := by
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [noise_law,if_true,sum_const,nsmul_eq_mul,card_univ,ZMod.card,matchRate]
  field_simp

theorem match_probability_test :
    b*projectTest (shared A B) (shared A B) +
    (1-b)*(∑ k, projectTest (shared A B) (lottery A B k)) =
      ∑ i, noisyTable b A B i i := by
  rw [match_probability,lottery_test,projectTest,dot_self,shared_unit,Complex.ofReal_one,map_one,matchRate]
  ring

omit [NeZero d] in
theorem advantage (a : 0 < b) (h : 1 < d) :
    1/(d:ℝ) < matchRate b d := by
  have k : 1 < (d:ℝ) := by exact_mod_cast h
  unfold matchRate; field_simp
  nlinarith only [mul_lt_mul_of_pos_left k a]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
theorem counted_energy (i : ZMod d) :
    Eigen (independentOp (copies G (Slots d))) (total d δ)
      (lottery (left P d) (right P d) i) := by
  have a := balanced_energy P i
  rw [Eigen] at a
  rw [Eigen,lottery,map_smul,a,smul_comm]

end ClockNetwork.Register
