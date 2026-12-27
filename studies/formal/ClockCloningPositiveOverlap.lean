import Formal.ClockCloningLoss

/-!
The overlap of the two middle columns costs strictly more than one tied row. This obstructs a coherent superposition of the two shifts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Single
open Unique Operational

theorem smallest (h : 0 ≤ a) (q : ZMod d) :
    perEntry a (upper d) ≤ perEntry a q := by
  have u : (Witness.count (upper d):ℝ) ≤ Witness.count q := by
    norm_cast
    rw [Witness.count,Witness.count,upper_val]
    omega
  have mul (r : ZMod d) :
      Witness.price a r * Witness.count r = (d:ℝ)*(1+a)-a*Witness.count r := by
    have p : 0 < (Witness.count r:ℝ) := Nat.cast_pos.mpr (count_pos r)
    have m := cost_eq a r
    rw [eq_div_iff p.ne'] at m
    linarith
  have t (r : ZMod d) : 0 < Witness.price a r * Witness.count r :=
    mul_pos (price_pos h r) (Nat.cast_pos.mpr (count_pos r))
  simp only [perEntry,div_eq_mul_inv,← mul_inv]
  rw [inv_le_inv₀ (t _) (t _),mul,mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left u h) _

def shared (d : ℕ) [NeZero d] (a : ℝ) := ∑ k : ZMod d, ∑ j, overlap a j k

theorem extra (h : 0 ≤ a) (n : center d ≠ upper d) : tie d a < shared d a := by
  have o (j k : ZMod d) : 0 ≤ overlap a j k := by
    rw [Unique.overlap]
    split
    · exact (mul_pos (entry_pos h _) (entry_pos h _)).le
    exact le_rfl
  have p (j k : ZMod d) (t : centralPair j k) :
      tie d a ≤ ∑ i, overlap a i k := by
    apply le_trans _ (single_le_sum (s:=univ) (f:=fun i => overlap a i k)
      (fun i _ => o i k) (mem_univ j))
    change tie d a ≤ Unique.overlap a j k
    rw [Unique.overlap,if_pos t,tie,sq]
    exact mul_le_mul (smallest h _) (smallest h _) (entry_pos h _).le (entry_pos h _).le
  have w : 0 < ∑ i, overlap a i (center d) :=
    (tie_pos h).trans_le (p (upper d) (center d) (Nat.add_comm _ _))
  unfold shared
  rw [← add_sum_erase _ _ (mem_univ (upper d))]
  exact lt_add_of_le_of_pos (p (center d) (upper d) rfl)
    (w.trans_le (single_le_sum (fun k _ => sum_nonneg fun i _ => o i k)
      (mem_erase.mpr ⟨n,mem_univ _⟩)))

end Single

end ClockNetwork.Cloning
