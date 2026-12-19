import Formal.ClockEventDialQuestion

/-!
Mix the true offset with a uniform independent answer.
For any grouping the constant part of the effect drops
out of the energy commutator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
variable (t : ℝ) (u : 0 ≤ t) (v : t ≤ 1)
def rule (i : ZMod d) (q : Choice d) := t * point (lag q) i + (1-t)/(d:ℝ)
def reportLag (d : ℕ) [NeZero d] (X Y : Type) (i : ZMod d) := dialTest (rule t i) X Y
omit [NeZero d] in
theorem sum_rule (S : Finset (ZMod d)) (q : Choice d) :
    ∑ i ∈ S, rule t i q = blend (answers S) t (fraction d S.card) q := by
  simp only [rule,sum_add_distrib,← mul_sum,point,sum_ite_eq',sum_const,nsmul_eq_mul,
    blend,answers,tick,fraction]
  ring

omit [Fintype X] [Fintype Y] in
theorem event_rule (S : Finset (ZMod d)) :
    (∑ i ∈ S, reportLag t d X Y i) =
      dialTest (blend (answers S) t (fraction d S.card)) X Y := by
  apply LinearMap.ext
  intro w
  funext z
  simp only [reportLag,LinearMap.sum_apply,sum_apply,test_value,← sum_mul,
    ← Complex.ofReal_sum,sum_rule]

omit [Fintype X] [Fintype Y] in
theorem normalized :
    (∑ i, reportLag t d X Y i) = 1 := by
  rw [event_rule]
  have g (q : Choice d) : blend (answers univ) t (fraction d (univ:Finset (ZMod d)).card) q = 1 :=
    by simp [blend,answers,tick,fraction,ZMod.card]
  apply LinearMap.ext
  intro w
  funext z
  rw [test_value,g,Complex.ofReal_one,one_mul,Module.End.one_apply]

include u v in
theorem valid_rule (S : Finset (ZMod d)) (q : Choice d) :
    blend (answers S) t (fraction d S.card) q ∈ Set.Icc (0:ℝ) 1 := by
  have a := interval (show S.card ≤ d by simpa [ZMod.card] using card_le_univ S)
  have p := mul_nonneg (sub_nonneg.mpr v) a.1
  have b := mul_le_of_le_one_right (sub_nonneg.mpr v) a.2
  rw [blend]
  rcases lag_bit S q with g|g <;> rw [g] <;> constructor <;> linarith

include u v in
theorem priced (S : Finset (ZMod d)) (z : t*fee L (fraction d S.card) ≤ ε) :
    usable L (∑ i ∈ S, reportLag t d X Y i) ε := by
  rw [event_rule]
  refine ⟨test_effect _ (valid_rule t u v S),test_sharp _ _,fun w => ?_⟩
  rw [blend_defect]
  have a := lag_cost L S w
  have y := pow_le_pow_left₀ (show 0 ≤ t*fee L (fraction d S.card) by unfold fee;positivity) z 2
  rw [mul_pow] at y
  have e : t^2*weight (Tolerance.residual L (dialTest (answers S) X Y) w) ≤ ε^2*weight w :=
    (mul_le_mul_of_nonneg_left a (sq_nonneg t)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right y (weight_nn _))
  simpa only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum,Complex.normSq_ofReal,← sq] using e

end ClockNetwork.Event
