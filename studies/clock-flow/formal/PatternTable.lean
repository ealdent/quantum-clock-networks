import ClockFlow.PatternPhase

/-! A strictly positive table of binary settings and records. Either
side alone is perfectly uniform. Changes can be arbitrarily small. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ} {R : Finset (Rule J)}

def signal (R : Finset (Rule J)) (x y : Bits J) :=
  ∑ r ∈ R, value (x r.2)*character r.1 y

def size (J : Type*) [Fintype J] [DecidableEq J] := (Fintype.card (Bits J):ℝ)

def law (R : Finset (Rule J)) (a : ℝ) (x y : Bits J) :=
  (1+a*signal R x y)/size J

theorem size_pos (J : Type*) [Fintype J] [DecidableEq J] : 0<size J := by
  unfold size
  positivity

omit [Fintype J] [DecidableEq J] in
theorem signal_bound (R : Finset (Rule J)) (x y : Bits J) :
    |signal R x y| ≤ R.card := by
  unfold signal
  apply (abs_sum_le_sum_abs _ _).trans
  simp [abs_mul,value_norm,char_norm]

theorem law_pos (h : 0<a) (s : a*R.card<1) (x y : Bits J) :
    0<law R a x y := by
  apply div_pos _ (size_pos _)
  have m := (abs_le.mp (signal_bound R x y)).1
  linarith only [s,mul_le_mul_of_nonneg_left m h.le]

theorem law_close (h : 0<a) {e : ℝ} (s : a*R.card<e) (x y : Bits J) :
    |size J * law R a x y - 1| < e := by
  rw [law,mul_div_cancel₀ _ (size_pos J).ne',add_sub_cancel_left,abs_mul,abs_of_pos h]
  exact (mul_le_mul_of_nonneg_left (signal_bound R x y) h.le).trans_lt s

theorem law_sum {f : Bits J → ℝ} (h : ∑ x, f x=0) (a : ℝ) :
    ∑ x, (1+a*f x)/size J=1 := by
  rw [← sum_div,sum_add_distrib,← mul_sum,h,mul_zero,add_zero,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  exact div_self (size_pos J).ne'

theorem law_row (c : proper R) (a : ℝ) (x : Bits J) : ∑ y, law R a x y=1 := by
  apply law_sum (f:=signal R x)
  unfold signal
  rw [sum_comm]
  apply sum_eq_zero
  intro r m
  rw [← mul_sum,char_sum (c _ m),mul_zero]

theorem law_column (R : Finset (Rule J)) (a : ℝ) (y : Bits J) : ∑ x, law R a x y=1 := by
  apply law_sum (f:=fun x => signal R x y)
  unfold signal
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  apply cancel_pair r.2
  intro x
  simp [Cube.flip,value_not]

end ClockFlow.Schedule
