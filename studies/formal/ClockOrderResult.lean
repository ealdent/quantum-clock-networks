import Formal.ClockOrderAverage

/-!
All-trial order correlations and an explicit violation starting at six
sites. These two observers need joint control of alternating clocks. No
energy filter, measurement of a starting site or click selection is used.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open scoped Real
def equalAxes : Fresh.Axes where
  c := √2/2
  s := √2/2
  unit := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num

def zzRate (n : ℕ) := 1 - 2 / Circle.multiplicity n
def xxRate (n : ℕ) := 1 - n / Circle.multiplicity n
def signal (n : ℕ) := (√2) * (2 - ((n:ℝ)+2) / Circle.multiplicity n)

omit [NeZero n] [Fact (2 < n)] in
theorem value (n : ℕ) :
    2 * (equalAxes.c * zzRate n + equalAxes.s * xxRate n) = signal n := by
  simp only [equalAxes,zzRate,xxRate,signal]
  ring

omit [NeZero n] [Fact (2 < n)] in
theorem six : signal 6 = 3*√2/2 := by
  norm_num [signal,Circle.multiplicity,Nat.choose]
  ring

omit [NeZero n] [Fact (2 < n)] in
theorem from_six (d : 6 ≤ n) : 2 < signal n := by
  have a : 6 ≤ (n:ℝ) := by exact_mod_cast d
  have b : 2*((n:ℝ)+2) ≤ Circle.multiplicity n := by
    unfold Circle.multiplicity
    nlinarith [choose_two n,mul_nonneg (sub_nonneg.mpr a) (by linarith : (0:ℝ) ≤ n+1)]
  have c : ((n:ℝ)+2) / Circle.multiplicity n ≤ 1/2 :=
    (div_le_iff₀ (multiplicity_pos _)).mpr (by linarith)
  have r : 4/3 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [signal]
  nlinarith [Real.sqrt_nonneg 2]

variable [NeZero q] (S : Split n) (e : (n:ZMod q) ≠ 0) (u : Wave n q)
variable (g : Wall.energy (fixed (graph n)) u = 0)
include e g

theorem components :
    signs S (attach u) = zzRate n * weight u ∧ overlap S (attach u) = xxRate n * weight u := by
  obtain ⟨k,p⟩ := (Wall.zero _ e u).mp g
  rw [first e u k p S,second e u k p S,measure e u k p,zzRate,xxRate]
  have h := multiplicity_pos n
  constructor <;> field_simp

theorem exact_score (a : weight u = 1) : Bell.score (setup S equalAxes) (attach u) = signal n := by
  obtain ⟨p,h⟩ := components S e u g
  rw [score,p,h,a,mul_one,mul_one,value]

theorem violation (d : 6 ≤ n) (a : weight u = 1) :
    2 < Bell.score (setup S equalAxes) (attach u) := by
  rw [exact_score S e u g a]
  exact from_six d

end ClockNetwork.OrderBell
