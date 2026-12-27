import Formal.ClockSharpness

/-!
Sharpness also holds for a single pure normalized preparation, with a
single allowed origin. No mixed-state assumption is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real

def oneSeed (r : Wall.Index n q) (s : Wall.Index n q) :=
  if s = r then (√(normFactor n):ℂ)⁻¹ else 0

def atOne (r : Wall.Index n q) := climbed (oneSeed r)

omit [Fact (2 < n)] [NeZero n] [NeZero q] in
theorem stays (S : Split n) (r : Wall.Index n q) :
    part S (oneSeed r) (S.side r.1) = oneSeed r := by
  funext i
  by_cases k : i = r
  · subst i; simp [part]
  simp [part,oneSeed,k]

theorem singleton_mass (r : Wall.Index n q) :
    weight (oneSeed r) = 1 / normFactor n := by
  have p := norm_pos (n:=n) Fact.out
  rw [weight,sum_eq_single r]
  · simp [oneSeed,Complex.normSq_ofReal,← sq,Real.sq_sqrt p.le]
  · intro x _ c; simp [oneSeed,c]
  simp

variable (e : (n:ZMod q) ≠ 0) (S : Split n) (r : Wall.Index n q)
include e

theorem fixed_origin :
    weight (atOne r) = 1 ∧ Wall.energy (fixed (graph n)) (atOne r) = expenseRatio n ∧
    overlap S (attach (atOne r)) = 0 ∧ reading S (atOne r) = √2 := by
  have p := norm_pos (n:=n) Fact.out
  have a : weight (atOne r) = 1 := by
    rw [atOne,measured e,singleton_mass,mul_one_div,div_self p.ne']
  have d : overlap S (attach (atOne r)) = 0 := by
    have k := x_value e S (oneSeed r) (S.side r.1)
    rw [stays] at k
    exact k
  refine ⟨a,?_,d,?_⟩
  · rw [atOne,paid e,singleton_mass,mul_one_div,expenseRatio]
  rw [reading_eq,d,add_zero]
  unfold atOne at a ⊢
  rw [z_value,a,mul_one]

end ClockNetwork.Layer
