import Formal.ClockSelectorRemainder

/-!
An invariant test certifies the synchronized clock for mixed
states too. Each vector can carry its own ensemble weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)
variable (s : SymmetricOp G) (k : Lower G 1) (d : 0 ≤ δ)

def check (m : ℕ) := verify (prepared P (m+1)) (shared_unit ..)

include s
theorem invariant (m : ℕ) : Invariant (combined P a m) (check P m) :=
  commutes _ _ _ (combined_sym P a s m) _ (shared_eigen P a m)

include k d
theorem fidelity (hm : 0 < m) (h : δ ≤ a) (v : Sides m X → ℂ) :
    margin m δ a * (weight v - projectTest (prepared P (m+1)) v) ≤
      energy P a v - total (m+1) δ * weight v := by
  have q : weight (prepared P (m+1)) = 1 := shared_unit ..
  have p := lower_gap P s k hm d h _ (perpendicular _ v q)
  rw [energy,removed_mass _ _ q,removed_energy _ _ _ _ q (combined_sym P a s m)
    (shared_eigen P a m)] at p
  unfold energy projectTest
  linarith only [p]

variable {I : Type} [Fintype I] (u : I → Sides m X → ℂ) (e : ∑ i, weight (u i) = 1)
include e

theorem stable (hm : 0 < m) (h : δ < a) :
    1 - (∑ i, energy P a (u i) - total (m+1) δ) / margin m δ a ≤
      ∑ i, ((check P m).effect 0 (u i) (u i)).re := by
  have p := sum_le_sum (s:=univ) (fun i _ => fidelity P a s k d hm h.le (u i))
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,e,mul_one] at p
  simp only [check,accepts]
  rw [sub_le_comm,le_div_iff₀ (margin_pos hm d h),mul_comm]
  exact p

theorem separable_cost (hm : 0 < m) (h : δ < a)
    (p : ∀ i, ∃ v w, u i = pairWave v w) :
    total (m+1) δ + margin m δ a * (1 - 1/((m:ℝ)+1)) ≤ ∑ i, energy P a (u i) := by
  have r := stable P a s k d u e hm h
  simp only [check,accepts,prepared] at r
  have b := separable_test (left P (m+1)) (right P (m+1)) u p e
  rw [Nat.cast_add,Nat.cast_one] at b
  have w := r.trans b
  rw [sub_le_comm,le_div_iff₀ (margin_pos hm d h),mul_comm] at w
  linarith only [w]

end ClockNetwork.Selection
