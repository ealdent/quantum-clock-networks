import Formal.ClockEventThreshold

/-!
Shuffle a fixed subset of the offset labels.
Averaging over permutations tests every label
equally and keeps the number of yes labels fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {d : ℕ} [NeZero d]

abbrev Shuffle (d : ℕ) := Equiv.Perm (ZMod d)
def reps (d : ℕ) [NeZero d] := (Fintype.card (Shuffle d):ℝ)
def tick (S : Finset (ZMod d)) (i : ZMod d) : ℝ := if i ∈ S then 1 else 0
def rename (S : Finset (ZMod d)) (e : Shuffle d) := univ.filter (fun i => e i ∈ S)
variable (S : Finset (ZMod d)) (e : Shuffle d) (i j : ZMod d)
theorem reps_pos : 0 < reps d := by
  unfold reps
  exact_mod_cast (Fintype.card_pos (α:=Shuffle d))

omit [NeZero d] in
theorem tick_bit : bit (tick S) := fun x => by rw [tick];split <;> simp
theorem tick_sum : ∑ x, tick S x = (S.card:ℝ) := by simp [tick]
theorem renamed : tick (rename S e) i = tick S (e i) := by simp [tick,rename]
theorem same_size : (rename S e).card = S.card := by
  have k : (↑(rename S e).card:ℝ) = S.card := by
    rw [← tick_sum,← tick_sum]
    simp_rw [renamed]
    exact Equiv.sum_comp e (tick S)
  exact_mod_cast k

theorem exchange :
    ∑ π : Shuffle d, tick S (π i) = ∑ π : Shuffle d, tick S (π j) := by
  symm
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π => ?_
  change _ = tick S ((π * Equiv.swap i j) i)
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]

theorem frequency :
    ∑ π : Shuffle d, tick S (π i) = reps d * fraction d S.card := by
  have e : ∑ j, ∑ π : Shuffle d, tick S (π j) =
      ∑ _ : ZMod d, ∑ π : Shuffle d, tick S (π i) :=
    sum_congr rfl fun j _ => exchange S j i
  rw [sum_comm] at e
  have z (π : Shuffle d) : ∑ j, tick S (π j) = (S.card:ℝ) :=
    (Equiv.sum_comp π (tick S)).trans (tick_sum S)
  simp only [z,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at e
  unfold reps fraction
  rw [← mul_div_assoc,eq_div_iff pos_d.ne',mul_comm]
  exact e.symm

end ClockNetwork.Event
