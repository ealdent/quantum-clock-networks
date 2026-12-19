import Formal.ClockWitnessMoments

/-!
The mean cost of a uniformly occupied set of residues is
(d²-1)/6. The finite sum includes both endpoints correctly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

def spread (d : ℕ) := ((d:ℝ)^2-1)/6

omit [NeZero d] in
theorem polynomial (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ)*((d:ℝ)-i) = (n:ℝ)*(n-1)*(3*d-2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem index_sum (f : ℕ → ℝ) :
    ∑ q : ZMod d, f q.val = ∑ i ∈ range d, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (ZMod.finEquiv d).toEquiv _ _ fun i => ?_
  cases d with
  | zero => exact False.elim ((NeZero.ne (0:ℕ)) rfl)
  | succ => rfl

theorem cost_sum : ∑ q : ZMod d, cost q = (d:ℝ) * spread d := by
  unfold cost
  rw [index_sum (fun i => (i:ℝ)*((d:ℝ)-i)),polynomial,spread]
  ring

end ClockNetwork.Witness
