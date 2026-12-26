import Formal.ClockArithmeticTransfer

/-!
Center each block using the common multiple 60. The subtracted
term is an integer because the sum of the roots is an integer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Spectrum
variable {n : ℕ}

def center (k : ℤ) (c : Fin n → ℤ) (i : Fin n) := 60*c i - k*(∑ j, c j)

theorem balanced (k : ℤ) (c : Fin n → ℤ) (m : (n:ℤ)*k = 60) :
    ∑ i, center k c i = 0 := by
  simp only [center,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc]
  rw [mul_comm k,m,sub_self]

def Constant (c : Fin n → ℤ) := ∀ i j, c i = c j

theorem uniform {k : ℤ} {c : Fin n → ℤ} (h : center k c = 0) : Constant c := by
  intro i j
  have e := congrFun h i
  have a := congrFun h j
  simp only [center,Pi.zero_apply] at e a
  omega

theorem shift (y : Fin n → ℝ) (k b : ℤ) (c : Fin n → ℤ)
    (h : ∑ i, y i = (b:ℝ)) : blend y (center k c) =
    60*blend y c - ((k*b*(∑ i, c i) : ℤ):ℝ) := by
  unfold blend center
  push_cast
  rw [← h]
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [← sum_mul]
  ring

end ClockNetwork.Arithmetic
