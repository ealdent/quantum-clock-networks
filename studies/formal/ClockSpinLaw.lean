import Formal.ClockReadings
import Formal.ClockPoincare

/-!
Physical Born weights on the whole two-hand basis. A normalized
stationary vector induces exactly the uniform law on clock records,
irrespective of either gate or the selected input spin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)

variable [Fintype B] (w : Spin A D)

def state := trajectory l r f (fun s => level f * w s)

theorem at_valid (z : Base n B) (e : ValidAt f z) (s : A × D) :
    state l r f w z s = level f * evolve l r (reading z true) (reading z false) w s := by
  rw [state,trajectory_scale,trajectory,if_pos e]

theorem invalid (z : Base n B) (e : ¬ValidAt f z) : state l r f w z = 0 :=
  if_neg e

theorem uniform (unit : weight w = 1) (z : Base n B) (a : ValidAt f z) :
    weight (state l r f w z) = 1 / (count f:ℝ) := by
  rw [show state l r f w z = _ from funext (at_valid l r f w z a),
    weight_scale,evolve_norm,unit,mul_one,level_sq]

theorem unit_state (h : weight w = 1) :
    power (state l r f w) = 1 ∧ energy l r f (state l r f w) = 0 ∧
    pin w (state l r f w) = 0 := by
  have z : energy l r f (state l r f w) = 0 := selected ..
  have q := (pinned l r f w h (state l r f w)).mpr ⟨level f,rfl⟩
  rw [z,zero_add] at q
  refine ⟨?_,z,q⟩
  have p : (count f:ℝ) ≠ 0 := by exact_mod_cast (count_pos _).ne'
  have e : ∑ _a : Good f, (1 / (count f:ℝ)) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ p
  refine Eq.trans (Eq.symm ?_) e
  apply Fintype.sum_of_injective (put f) (put f).injective
  · intro z n
    rw [invalid _ _ _ _ _ (mt (valid_range f z).mpr n)]
    simp [weight]
  exact fun a => (uniform l r f w h _ (placed f a)).symm

def expectation (u : Base n B → Spin A D) (P : Base n B → ℝ) :=
  ∑ z, weight (u z) * P z

theorem weighted (h : weight w = 1) (P : Base n B → ℝ) :
    expectation (state l r f w) P = (∑ a : Good f, P (put f a)) / count f := by
  rw [expectation,div_eq_mul_inv,sum_mul]
  symm
  apply Fintype.sum_of_injective (put f) (put f).injective
  · intro z n
    rw [invalid _ _ _ _ _ (mt (valid_range f z).mpr n)]
    simp [weight]
  intro a
  rw [uniform _ _ _ _ h _ (placed f a),one_div,mul_comm]

theorem enumerate (h : weight w = 1) (P : Base n B → ℝ) :
    expectation (state l r f w) P =
      (∑ t, ∑ g : Option (Gap n), P (branch f t g)) / casesCount n := by
  rw [weighted _ _ _ _ h,state_count,← Equiv.sum_comp (refit (track n) f).symm (fun a => P (put f a)),
    ← Equiv.sum_comp (pictures n) (fun z => P (put f ((refit (track n) f).symm z))),
    Fintype.sum_prod_type]
  rfl

/-- Average over all particle positions. The separate all-dormant
configuration at reading (0,0) remains in the denominator. -/
theorem law (h : weight w = 1) (P : ℕ → ℕ → ℝ) :
    expectation (state l r f w) (fun z => P (reading z true) (reading z false)) =
      (P 0 0 + ∑ g : Gap n, P (lo g) (n-1-hi g)) / Circle.multiplicity n := by
  rw [enumerate _ _ _ _ h]
  simp only [Fintype.sum_option,no_ticks,(lengths _ _ _).1,(lengths _ _ _).2,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,casesCount,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Circle.multiplicity]
  rw [mul_div_mul_left _ _ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)]

end ClockNetwork.Hands
