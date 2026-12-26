import Formal.ClockBinaryStatesPriors

/-!
Pool preparations with the same correct answer. A zero-weight
ticket contributes the zero matrix, whether or not its vector was
normalized. Only the matrix is supplied to the reader.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

def given (b : Bool) (t : Ticket n) := allocation L b t / prior L b
def pooled (b : Bool) : Mat X := ∑ t, given L b t • ray (vector L t)

theorem prior_nn (b : Bool) : 0 ≤ prior L b :=
  sum_nonneg fun _ _ => allocation_nn L b _

theorem given_nn (b : Bool) (t : Ticket n) : 0 ≤ given L b t :=
  div_nonneg (allocation_nn L b t) (prior_nn L b)

theorem active {b : Bool} {t : Ticket n} (q : given L b t ≠ 0) :
    t.2.2 = b ∧ 0 < draw L t := by
  have p : allocation L b t ≠ 0 := fun h => q (by simp [given,h])
  have h : t.2.2 = b := by
    by_contra g
    exact p (if_neg g)
  exact ⟨h,lt_of_le_of_ne (draw_nn _ _) (fun e => p ((if_pos h).trans e.symm))⟩

theorem normalized {b : Bool} (p : 0 < prior L b) :
    ∑ t, given L b t = 1 := by
  unfold given
  rw [← sum_div]
  exact div_self p.ne'

theorem density {b : Bool} (p : 0 < prior L b) : State (pooled L b) := by
  refine ⟨sum_psd _ _ (given_nn _ _),?_⟩
  rw [pooled,Matrix.trace_sum,← Complex.ofReal_one,← normalized L p,Complex.ofReal_sum]
  apply sum_congr rfl
  intro t _
  rw [Matrix.trace_smul,trace_ray,Complex.real_smul]
  by_cases g : given L b t = 0
  · simp [g]
  rw [legal L t (active L g).2,Complex.ofReal_one,mul_one]

theorem bayes {b : Bool} (p : 0 < prior L b) (t : Ticket n) :
    prior L b * given L b t = allocation L b t := by
  rw [given,mul_div_cancel₀ _ p.ne']

end ClockNetwork.BinaryStates
