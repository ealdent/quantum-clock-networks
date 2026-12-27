import Formal.ClockEventAverage

/-!
If every k-element subset of the reported differences
has the same commutator bound, a single contrast limits
the mean score. This includes individual answers and
the strongest possible group size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
variable (k : ℕ) (u : 0 < k) (v : k < d)
local notation "ρ" => fraction d k

def sizeTest := (∑ i, M i) = 1 ∧ (∀ i, Apparatus.Effect (M i) ∧ Sharp L (M i)) ∧
  ∀ S : Finset (ZMod d), S.card = k → usable L (∑ i ∈ S, M i) ε
def lagTest := (∑ i, M i) = 1 ∧ ∀ S : Finset (ZMod d), usable L (∑ i ∈ S, M i) ε
def rate := min 1 (ε / fee L ρ)
def top := (1+((d:ℝ)-1)*rate L ε k)/d

include u v in
theorem spread_pos : 0 < spread ρ := by
  have w : 0 < (k:ℝ) := by exact_mod_cast u
  exact mul_pos (div_pos w pos_d) (sub_pos.mpr ((div_lt_one pos_d).mpr (by exact_mod_cast v)))

theorem all_sizes (m : lagTest L M ε) : sizeTest L M ε k := by
  have p (i : ZMod d) : usable L (M i) ε := by simpa using m.2 {i}
  exact ⟨m.1,fun i => ⟨(p i).1,(p i).2.1⟩,fun S _ => m.2 S⟩

include u v d2 h b
theorem upper (m : sizeTest L M ε k) : score L r M ≤ top L ε k := by
  obtain ⟨S,_,s⟩ := exists_subset_card_eq (s:=(univ:Finset (ZMod d)))
    (n:=k) (by rw [card_univ,ZMod.card];exact v.le)
  have j := pos_d (d:=d)
  have a := spread_pos k u v
  have w (π : Shuffle d) :
      bias (answers (rename S π)) ρ (answer L r M (rename S π)) ≤ ε / fee L ρ := by
    have z := (same_size S π).trans s
    have g := same_density (rename S π)
    rw [z] at g
    have e := response_bound d2 L _ r h ε b (m.2.2 _ z) _ (lag_bit _) ρ a g
    exact (le_abs_self _).trans ((le_div_iff₀ (fee_pos L _ a)).mpr ((mul_comm ..).le.trans e))
  have e := sum_le_sum (s:=univ) (fun π _ => w π)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  have p : 0 ≤ (d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have z := mul_le_mul_of_nonneg_left e p
  have c := average L r h M m.1 S (by rwa [s])
  rw [s] at c
  rw [c] at z
  have y : d*score L r M-1 ≤ (d-1:ℝ)*(ε/fee L ρ) := by
    apply le_of_mul_le_mul_left _ (reps_pos (d:=d))
    exact z.trans_eq (mul_left_comm ..)
  rw [top,le_div_iff₀ j,rate]
  rcases le_total 1 (ε/fee L ρ) with q|q
  · rw [min_eq_left q]
    nlinarith only [mul_le_mul_of_nonneg_left (score_upper L r h M (fun i => (m.2.1 i).1)) j.le]
  rw [min_eq_right q]
  linarith only [y]

end ClockNetwork.Event
