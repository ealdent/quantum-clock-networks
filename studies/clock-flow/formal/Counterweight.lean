import ClockFlow.FinitePort
import ClockFlow.EarlierLaw

/-! Two coefficients reproduce both solutions of the scalar
recurrence. This makes the early probe cancel at every later degree. -/
noncomputable section
namespace ClockFlow.Persistent
open Prediction
variable {q : ℝ} {l k : ℕ}

def coeff (q : ℝ) (l k : ℕ) := q^k*(1-(q^(l-k))^2)/(1-(q^l)^2)

structure Window (q : ℝ) (l k : ℕ) : Prop where
  pos : 0 < q
  small : q < 1
  length : 0 < l
  room : 2*k ≤ l

namespace Window
variable (w : Window q l k)
include w

theorem left_eq : coeff q l k + coeff q l (l-k)*q^l = q^k := by
  have a : k ≤ l := by linarith [w.room]
  have p : 0 < 1-(q^l)^2 := by
    nlinarith [pow_pos w.pos l,pow_lt_one₀ w.pos.le w.small w.length.ne']
  rw [coeff,coeff,Nat.sub_sub_self a]
  field_simp
  rw [show q^l = q^k*q^(l-k) by rw [← pow_add,Nat.add_sub_of_le a]]
  ring

theorem right_eq : coeff q l k * q^l + coeff q l (l-k) = q^(l-k) := by
  have a : k ≤ l := by linarith [w.room]
  have p : 0 < 1-(q^l)^2 := by
    nlinarith [pow_pos w.pos l,pow_lt_one₀ w.pos.le w.small w.length.ne']
  rw [coeff,coeff,Nat.sub_sub_self a]
  field_simp
  rw [show q^l = q^k*q^(l-k) by rw [← pow_add,Nat.add_sub_of_le a]]
  ring

theorem bounds (j : ℕ) : coeff q l j ∈ Set.Icc (0:ℝ) (q^j) := by
  have p : 0 < 1-(q^l)^2 := by
    nlinarith [pow_pos w.pos l,pow_lt_one₀ w.pos.le w.small w.length.ne']
  have a := pow_pos w.pos (l-j)
  have b := pow_le_one₀ w.pos.le w.small.le (n := l-j)
  have h := pow_le_pow_of_le_one w.pos.le w.small.le (Nat.sub_le l j)
  rw [coeff]
  refine ⟨div_nonneg (mul_nonneg (pow_pos w.pos j).le (by nlinarith)) p.le,?_⟩
  rw [div_le_iff₀ p]
  apply mul_le_mul_of_nonneg_left _ (pow_pos w.pos _).le
  nlinarith [pow_pos w.pos l]

theorem cancel {n j : ℕ} (u : j+l ≤ 2*n) :
    Mirror.weight q n (j+k) =
      coeff q l k * Mirror.weight q n j + coeff q l (l-k) * Mirror.weight q n (j+l) := by
  have a := w.room
  rw [Mirror.weight,Mirror.weight,Mirror.weight,
    show 2*n-(j+k) = 2*n-(j+l)+(l-k) by omega,show 2*n-j = 2*n-(j+l)+l by omega,
    pow_add,pow_add,pow_add,pow_add]
  linear_combination -q^j*w.left_eq - q^(2*n-(j+l))*w.right_eq

theorem cancel_rev {n j : ℕ} (u : j+l ≤ 2*n) :
    Mirror.weight q n (j+(l-k)) =
      coeff q l k * Mirror.weight q n (j+l) + coeff q l (l-k) * Mirror.weight q n j := by
  have a := w.room
  have e (t : ℕ) (h : t ≤ 2*n) : Mirror.weight q n (2*n-t) = Mirror.weight q n t := by
    rw [Mirror.weight,Mirror.weight,Nat.sub_sub_self h,add_comm]
  have z := w.cancel (j := 2*n-(j+l)) (n := n) (by omega)
  rw [show 2*n-(j+l)+k = 2*n-(j+(l-k)) by omega,e _ (by omega),e _ u,
    show 2*n-(j+l)+l = 2*n-j by omega,e _ (by omega)] at z
  exact z

end Window
end ClockFlow.Persistent
