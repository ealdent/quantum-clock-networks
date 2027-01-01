import ClockFlow.PredictThird

/-! The exact endpoint of the composition guarantee. Both
nonidentity elements predict a flip with probability three quarters. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real Finset

def report (g : Three) (i : Bool) := if g.toAdd=0 then i else !i

theorem alternate (i : Bool) (v : Bit) (k : axes.zone i v) (a b : ℝ) :
    born meter (!i) (rot a b v)=b^2 := by
  have t := split_sq v
  rw [k.1] at t
  have h := k.2
  cases i <;> simp at h <;> simp [h] at t <;>
    simp [measured,rot,h,Real.norm_eq_abs,mul_pow,sq_abs,← t]

theorem endpoint (g : Three) (i : Bool) (v : Bit) (k : axes.zone i v) :
    born meter (report g i) (thirds.apply g v) = if g.toAdd=0 then 1 else 3/4 := by
  by_cases h : g.toAdd=0
  · have e : g=1 := Multiplicative.toAdd.injective h
    rw [report,if_pos h,if_pos h,e,thirds.one,measured]
    have t := split_sq v
    rw [k.1] at t
    have b := k.2
    cases i <;> simp at b <;> simp [b] at t <;> simpa using t.symm
  rw [report,if_neg h,if_neg h]
  change born meter (!i) (rot (c g) (s g) v) = _
  rw [alternate i v k,s,if_neg h]
  split <;> linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def third : Three := .ofAdd 1

theorem inconsistent (i : Bool) :
    report (third*third) i ≠ report third (report third i) := by
  cases i <;> decide

theorem optimal {α : ℝ} (b : 0 ≤ α) (a : α < √3/2) : accurate thirds axes α report := by
  intro g i x u
  apply (witness meter b).mp
  rw [endpoint _ i x u]
  have d : (√3/2)^2=(3:ℝ)/4 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have p : α^2 < (√3/2)^2 := by nlinarith
  split <;> linarith

end ClockFlow.SharpPrediction
