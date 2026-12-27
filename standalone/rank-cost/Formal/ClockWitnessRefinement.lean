import Formal.ClockWitnessRobust

/-!
Refine a clock detector into branches labeled by a time
or by a coordinate in the orthogonal remainder. Summing
with the reporting probabilities recovers the given POVM.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
abbrev Slot (d : ℕ) (X : Type) := ZMod d ⊕ X

def decoded (A : Family (ZMod d) X) (u : X → ℂ) : Slot d X → ℂ :=
  Sum.elim (A.coefficients u) (A.restPart u)

def report (t : ZMod d) : Slot d X → ℝ :=
  Sum.elim (fun i => if i=t then 1 else 0) (fun _ => 1/(d:ℝ))

variable (A : Family (ZMod d) X) (u v : X → ℂ) (t : ZMod d)

theorem decoded_dot : dot (decoded A u) (decoded A v) = dot u v := by
  rw [dot,Fintype.sum_sum_type]
  change dot (A.coefficients u) (A.coefficients v) + dot (A.restPart u) (A.restPart v) = _
  rw [A.split,add_sub_cancel]

theorem decoded_mass :
    ∑ i, Complex.normSq (decoded A u i) = weight u := by
  apply Complex.ofReal_injective
  exact (dot_self _).symm.trans ((decoded_dot A u u).trans (dot_self _))

theorem reports_effect :
    ∑ i, (report t i:ℂ) * (conj (decoded A u i) * decoded A v i) =
      A.detector.effect t u v := by
  rw [Fintype.sum_sum_type]
  simp only [report,decoded,Sum.elim_inl,Sum.elim_inr,ite_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,
    ← mul_sum]
  change conj (dot (A.vec t) u) * dot (A.vec t) v +
    (_:ℂ) * dot (A.restPart u) (A.restPart v) = A.element t u v
  rw [A.split,dual,Family.element,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast,one_div,inv_mul_eq_div]

end ClockNetwork.Witness
