import Formal.ClockCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Fourier analysis of the empty ring in the unnormalised, unit-edge
Laplacian convention. This fixes the constant in the gap estimate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate
open Real

omit [Fact (2 < n)] in
section

theorem harmonic_unit (i : ZMod n) : Complex.normSq (ZMod.stdAddChar i) = 1 := by
  rw [ZMod.stdAddChar_apply,Complex.normSq_eq_norm_sq,_root_.Circle.norm_coe,one_pow]

theorem harmonic_sum (i : ZMod n) :
    ∑ k, ZMod.stdAddChar (i*k) = if i = 0 then (n:ℂ) else 0 := by
  by_cases e : i = 0
  · simp [e,ZMod.card]
  let u (k : ZMod n) := ZMod.stdAddChar (i*k)
  have h : ZMod.stdAddChar i ≠ 1 := fun a =>
    e (ZMod.injective_stdAddChar (a.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have eq : (∑ k, u k) * ZMod.stdAddChar i = ∑ k, u k := by
    rw [sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1:ZMod n)) u)
    exact sum_congr rfl fun k _ => by
      simp [u,mul_add,AddChar.map_add_eq_mul]
  rw [if_neg e]
  exact (mul_eq_zero.mp (show (∑ k, u k) * (ZMod.stdAddChar i - 1) = 0 from by
    rw [mul_sub,mul_one,eq,sub_self])).resolve_right (sub_ne_zero.mpr h)

def fourier (u : ZMod n → ℂ) (k : ZMod n) :=
  ∑ j, u j * ZMod.stdAddChar (j*k)

theorem harmonic_pair (i j k : ZMod n) (a b : ℂ) :
    a * ZMod.stdAddChar (i*k) * conj (b * ZMod.stdAddChar (j*k)) =
    a * conj b * ZMod.stdAddChar ((i-j)*k) := by
  rw [map_mul (starRingEnd ℂ),sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  ring

theorem parseval (u : ZMod n → ℂ) :
    weight (fourier u) = n * weight u := by
  apply Complex.ofReal_injective
  simp only [weight,Complex.ofReal_sum,← Complex.mul_conj,fourier,map_sum,
    sum_mul,mul_sum,harmonic_pair,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,harmonic_sum,sub_eq_zero,mul_ite,mul_zero]
  rw [sum_ite_eq',if_pos (mem_univ _),mul_comm]

def grad (u : ZMod n → ℂ) (i : ZMod n) := u i - u (i-1)

theorem fourier_grad (u : ZMod n → ℂ) (k : ZMod n) :
    fourier (grad u) k = fourier u k * (1 - ZMod.stdAddChar k) := by
  simp only [fourier,grad,sub_mul,sum_sub_distrib,mul_sub,mul_one,sum_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod n))
    (fun j => u (j-1)*ZMod.stdAddChar (j*k))]
  exact sum_congr rfl fun i _ => by
    simp [add_mul,AddChar.map_add_eq_mul,mul_assoc]

def baseRate (n : ℕ) : ℝ := 4 * sin (π/n)^2

theorem chord (i : ZMod n) : Complex.normSq (1 - ZMod.stdAddChar i) =
    4 * sin (π * i.val / n)^2 := by
  rw [Complex.normSq_sub,harmonic_unit,map_one,one_mul,Complex.conj_re,
    ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,_root_.Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re,show 2*π*(i.val/n) = 2*(π*i.val/n) by ring,
    Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (π*i.val/n)]

end

omit [NeZero n] in
theorem base_pos : 0 < baseRate n := by
  have g : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from lt_trans (by decide) (Fact.out : 2 < n))
  have p : 0 < π/n := div_pos Real.pi_pos (by linarith)
  have l : π/n < π := (div_lt_self Real.pi_pos g)
  exact mul_pos (by norm_num) (pow_pos (sin_pos_of_pos_of_lt_pi p l) _)

omit [Fact (2 < n)] [NeZero n] in
theorem base_upper (n : ℕ) : baseRate n ≤ 4 * (π/n)^2 :=
  mul_le_mul_of_nonneg_left sin_sq_le_sq (by norm_num)

theorem first_chord : Complex.normSq (1 - ZMod.stdAddChar (1:ZMod n)) = baseRate n := by
  rw [chord,one_val,Nat.cast_one,mul_one]; rfl

theorem harmonic_gap {i : ZMod n} (e : i ≠ 0) :
    baseRate n ≤ Complex.normSq (1 - ZMod.stdAddChar i) := by
  have g : 2 < (n:ℝ) := by exact_mod_cast (Fact.out : 2 < n)
  have a := Real.pi_pos
  have k : 1 ≤ (i.val:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero i).mp e))
  have d : (i.val:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast (ZMod.val_lt i)
  let x := π * i.val / n
  have p : (0:ℝ) < n := by linarith
  have low : π/n ≤ x := div_le_div_of_nonneg_right (by nlinarith) p.le
  have hi : π/n ≤ π - x := by
    rw [le_sub_iff_add_le]
    unfold x
    rw [← add_div,div_le_iff₀ p]; nlinarith
  have s : 0 < π/n := div_pos a p
  have t : sin (π/n) ≤ sin x := by
    rcases le_total x (π/2) with u|u
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) u low
    rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hi
  rw [chord,baseRate]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sin_pos_of_pos_of_lt_pi s (div_lt_self a (by linarith))).le t 2)
    (by norm_num)

end ClockNetwork.Circle
