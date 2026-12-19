import Formal.ClockGuessBalanced

/-!
The usual wall reading extends to a complete measurement on
all physical basis words. A non-singleton defect set is sent
to label zero, which has no effect on either preparation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def wallMeter (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] : Dial n q where
  effect t u v := ∑ x, if Wall.site x.1 = t then conj (u x)*v x else 0
  adjoint t u v := by
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp [mul_comm]
  linear t u v w a b := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> ring
  nonneg t u := by
    rw [Complex.re_sum]
    refine sum_nonneg fun x _ => ?_
    split
    · rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    exact le_rfl
  total u v := by
    rw [sum_comm]
    simp [Readout.dot]

variable (t : ZMod n) (p : ℝ) (b : Bool)
variable (e : (n:ZMod q) ≠ 0)
include e

theorem wall_effect (f : Point n q → ℂ) (v : Wave n q) :
    (wallMeter n q).effect t (pack f) v = reduced t (pack f) v := by
  refine sum_congr rfl fun x _ => ?_
  by_cases k : Wall.Legal (rule n) x
  · obtain ⟨⟨i,a⟩,rfl⟩ := locate e k
    change (if (Wall.index (Wall.texture i.1 i.2)).1 = t then _ else _) = _
    rw [Wall.index_at e,localized t e]
    by_cases d : i.1 = t <;> simp [d]
  simp [outside e _ k]

theorem wall_post :
    (wallMeter n q).post t (joint b n q) = block t (joint b n q) := by
  funext y z
  rw [joint,Meter.shared,expansion]
  unfold rest travel
  rw [wall_effect t e,wall_effect t e,wall_effect t e,wall_effect t e]

theorem wall_state : givenAt p (wallMeter n q) = blended p q := by
  funext t x y
  rw [givenAt,unscaled,wall_post t false e,wall_post t true e]
  exact mixed_density p t e x y

theorem wall_only : Follows (givenAt p (wallMeter n q)) ↔ p = 0 ∨ p = 1 := by
  rw [wall_state p e,oriented_iff p e]

theorem wall_law (j : ZMod n) :
    (wallMeter n q).outcome j (conditioned b q t) = (law b t j:ℂ) := by
  rw [← prediction t j b e,conditioned,Meter.qubit,diagonal]
  unfold rest travel
  rw [wall_effect j e,wall_effect j e,wall_effect j e,wall_effect j e]

theorem wall_score :
    success p (wallMeter n q) (wallMeter n q) = (1+visibility n)/n := by
  apply from_diagonal
  intro j
  rw [wall_state p e]
  unfold blended
  rw [Meter.outcome_linear,wall_law j false e,wall_law j true e]
  simp only [law,sub_self,phase_zero,Complex.one_re,mul_one]
  ring

end ClockNetwork.Resonance
