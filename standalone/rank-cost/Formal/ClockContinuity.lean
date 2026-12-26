import Formal.ClockTwinCopy

/-!
Directed probability current on the physical transitions.
The divergence vanishes at stationarity and no real-valued record
can have a net drift. In a ground state even individual currents vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
def flow (a b : ℂ) := 2 * (conj a*b).im
def current (u : Wave n q) (x y : Basis n q) :=
  if Wall.Bond (rule n) x y then flow (u x) (u y) else 0

theorem flip_flow (a b : ℂ) : flow a b = -flow b a := by
  simp only [flow,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem flat_flow (a : ℂ) : flow a a = 0 := by linarith [flip_flow a a]

theorem no_diagonal (a : ℂ) (r : ℝ) : flow a (r*a) = 0 := by
  rw [flow,← mul_assoc,mul_comm (conj _),mul_assoc,mul_comm (conj _),
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_im,mul_zero]

variable (u : Wave n q) (x y : Basis n q)

omit [NeZero q] in
theorem flips : current u x y = -current u y x := by
  by_cases h : Wall.Bond (rule n) x y
  · rw [current,if_pos h,current,if_pos h.symm,flip_flow]
  simp [current,h,show ¬ Wall.Bond (rule n) y x from fun k => h k.symm]

omit [NeZero q] in
theorem bond_flow (y : Basis n q) :
    flow (u x) (if Wall.Bond (rule n) x y then u x - u y else 0) = -current u x y := by
  rw [current]; split
  · rw [flow,mul_sub,Complex.sub_im,mul_sub,← flow,flat_flow,zero_sub,flow]
  simp [flow]

theorem continuity : flow (u x) (H u x) = -∑ y, current u x y := by
  rw [explicit,flow,mul_add,Complex.add_im,mul_add,← flow,no_diagonal,zero_add,
    mul_sum,Complex.im_sum,mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun y _ => bond_flow u x y

variable (r : ℝ) (h : H u = (r:ℂ) • u)
include h
theorem balanced : ∑ y, current u x y = 0 := by
  rw [← neg_eq_zero,← continuity,h,Pi.smul_apply,smul_eq_mul,no_diagonal]

theorem no_drift (a : Basis n q → ℝ) :
    (∑ x, ∑ y, current u x y * (a y-a x)) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,balanced u _ r h,zero_mul,sub_zero]
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  rw [← sum_mul,show ∑ x, current u x y = 0 from ?_,zero_mul]
  simp only [fun x => flips u x y, sum_neg_distrib, balanced u y r h,neg_zero]

omit h in
theorem ground_still (e : (n:ZMod q) ≠ 0) (k : Wall.energy (rule n) u = 0) :
    current u x y = 0 := by
  rw [current]; split
  next m => rw [((Wall.zero _ e _).mp k).2 x y m,flat_flow]
  rfl

end ClockNetwork.Resonance
