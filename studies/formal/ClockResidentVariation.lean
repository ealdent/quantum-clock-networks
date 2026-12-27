import Formal.ClockResidentArc

/-! Without any assumptions about relative phases or weights, the
deficit of the sum of signs bounds the advantage in guessing a row.
This is a finite sum over the static state. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset
variable {n : ℕ} [NeZero n] (g : Wave n)

theorem budget :
    (∑ v, Complex.normSq (g v + g (shift v))) = 4 * Law.mass g - loss g := by
  have k : 4 * Law.mass g = ∑ a, (2 * Complex.normSq (g a) + 2 * Complex.normSq (g (shift a))) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp shift (fun a => Complex.normSq (g a)),
      Law.mass]
    ring
  rw [k,loss,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]
  ring

theorem edge (x y : ℂ) (r s : ℝ) :
    2*r*s*(Complex.normSq x - Complex.normSq y) ≤
    r^2 * Complex.normSq (x-y) + s^2 * Complex.normSq (x+y) := by
  have t := Trace.young (x-y) (x+y) r s
  have e : cross (x-y) (x+y) = 2*(Complex.normSq x - Complex.normSq y) := by
    simp [cross,Complex.mul_re,Complex.normSq_apply]
    ring
  rw [e] at t
  linarith

variable (h : 2 ≤ n)
include h
theorem oscillation (a b : Legal n) (r s : ℝ) :
    4*r*s*(Complex.normSq (g a) - Complex.normSq (g b)) ≤
      r^2 * loss g + s^2 * (4*Law.mass g - loss g) := by
  classical
  obtain ⟨S,k⟩ := arc h a b
  let d (v : Legal n) := Complex.normSq (g v) - Complex.normSq (g (shift v))
  have z : ∑ v, d v = 0 := by
    simp only [d,sum_sub_distrib]
    rw [Equiv.sum_comp shift (fun v => Complex.normSq (g v)),sub_self]
  have ls : (∑ v, if v ∈ S then d v else 0) = Complex.normSq (g a) - Complex.normSq (g b) := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    exact k (fun v => Complex.normSq (g v))
  rw [show 4*r*s*(Complex.normSq (g a) - Complex.normSq (g b)) =
      2*r*s * (2*(∑ v, if v ∈ S then d v else 0) - ∑ v, d v) by rw [z,ls]; ring,
    ← budget,loss,mul_sum,← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ S
  · simp only [hv,if_true,two_mul (d v),add_sub_cancel_left]
    exact edge _ _ r s
  · simp only [hv,if_false,mul_zero,zero_sub]
    have t := edge (g v) (g (shift v)) (-r) s
    unfold d
    linarith

theorem advantage (a : Legal n) (r s : ℝ) :
    4*r*s*(Complex.normSq (g a) - Law.mass g / (2*n)) ≤
      r^2 * loss g + s^2 * (4*Law.mass g - loss g) := by
  have t := sum_le_sum (s := univ) fun b _ => oscillation g h a b r s
  rw [← mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,count] at t
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at t
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n by positivity)
  rw [mul_left_comm (2*(n:ℝ)) (4*r*s),mul_sub (2*(n:ℝ)),
    mul_div_cancel₀ _ (by positivity),Law.mass]
  exact t

end ClockNetwork.Resident.Ring.Panel
