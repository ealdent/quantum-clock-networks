import Formal.ClockTrialsProtocol

/-!
Every finite reported probability is continuous even
in the topology of pointwise convergence of the tables.
Taking a union over stopping horizons preserves openness.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
variable {x : Table J} {F : Law J Y} {k : ℕ} {u v : Y}

theorem Tree.nonnegative (e : Tree k F) (g : Valid x) (y : Y) : 0 ≤ F x y := by
  induction e with
  | wait => exact le_rfl
  | done => unfold report; split <;> simp
  | ask j s _ _ l r =>
    exact add_nonneg (mul_nonneg (g j s).1 l) (mul_nonneg (sub_nonneg.mpr (g j s).2) r)
  | coin _ p _ _ l r =>
    exact add_nonneg (mul_nonneg p.1 l) (mul_nonneg (sub_nonneg.mpr p.2) r)

theorem Tree.conflict (e : Tree k F) (g : Valid x) (d : u ≠ v) :
    F x u + F x v ≤ 1 := by
  have h {p a b c d : ℝ} (l : p ∈ Set.Icc (0:ℝ) 1) (m : a+b ≤ 1) (n : c+d ≤ 1) :
      p*a+(1-p)*c + (p*b+(1-p)*d) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left m l.1,
      mul_le_mul_of_nonneg_left n (sub_nonneg.mpr l.2)]
  induction e with
  | wait => norm_num
  | done a =>
    by_cases l : a = u
    · simp [report,l,d]
    by_cases b : a = v <;> simp [report,l,b,d.symm]
  | ask j s _ _ l r => exact h (g j s) l r
  | coin _ b _ _ l r => exact h b l r

theorem unique {D : Process J Y} (g : Valid x)
    (a : majority D x u) (b : majority D x v) : u = v := by
  obtain ⟨n,l⟩ := a
  obtain ⟨m,r⟩ := b
  by_contra d
  obtain ⟨_,t⟩ := D.finite (max n m)
  linarith only [l,r,D.keep x g u (le_max_left n m),D.keep x g v (le_max_right n m),
    t.conflict g d]

theorem open_majority (D : Process J Y) (y : Y) : IsOpen {x | majority D x y} := by
  unfold majority
  rw [Set.setOf_exists]
  refine isOpen_iUnion fun n => ?_
  obtain ⟨_,h⟩ := D.finite n
  exact isOpen_lt continuous_const (h.continuous y)

end ClockNetwork.ClockTrials
