import Formal.ClockLayerFit
import Formal.ClockOrderAverage

/-!
Pair each position and color with the neighboring blank configuration
selected by the alternating bipartition. The permutation is an
involution. Its difference energy uses only a subset of the slides.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n]

open scoped ComplexConjugate
variable (S : Split n)

def mate (r : Wall.Index n q) : Wall.Index n q :=
  (go (S.side r.1) r.1, start (S.side r.1) r.2)

omit [NeZero n] in
theorem mate_twice : Function.Involutive (mate (q:=q) S) := by
  rintro ⟨t,c⟩
  simp only [mate,other,undo]
  cases S.side t <;> simp [start]

variable [NeZero q] (w : Wall.Index n q → ℂ)

def matching := weight (fun r => w r - w (mate S r))
def linked := ∑ r, (conj (w r) * w (mate S r)).re

theorem match_nn : 0 ≤ matching S w := Readout.positive _

theorem match_le : matching S w ≤ 2 * Wall.kinetic w := by
  rw [two_mul,← Wall.reverse_energy w]
  conv_rhs => rhs; rw [Wall.reverse_energy]
  rw [matching,Wall.kinetic,weight,weight,weight,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rcases r with ⟨t,c⟩
  cases k : S.side t
  · simp only [mate,k,start,go,Bool.false_eq_true,if_false]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  simp only [mate,k,start,go,if_true]
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

theorem matched : linked S w = weight w - matching S w / 2 := by
  let e : Wall.Index n q ≃ Wall.Index n q := ⟨mate S,mate S,mate_twice S,mate_twice S⟩
  have j : (∑ r, Complex.normSq (w (mate S r))) = weight w :=
    Equiv.sum_comp e (fun r => Complex.normSq (w r))
  have d (a b : ℂ) : Complex.normSq (a-b) =
      Complex.normSq a + Complex.normSq b - 2*(conj a*b).re := by
    rw [← neg_sub,Complex.normSq_neg,Complex.normSq_sub,mul_comm (conj a),add_comm]
  have b : matching S w = weight w + weight w - 2*linked S w := by
    rw [matching,weight]
    simp only [d,sum_sub_distrib,sum_add_distrib,← mul_sum,j]
    rfl
  rw [b]; ring

end ClockNetwork.Layer
