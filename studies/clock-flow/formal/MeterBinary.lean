import ClockFlow.MeterEffect
import Mathlib.Tactic.Module
import ClockFlow.FluxTwoSwaps

/-! Conserving projective instruments can use just two pointer
values. Application to the oriented comparison of two records. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux Flux.Record
open scoped ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I] {S : Obs I} {e : I → ℝ}

def plus (S : Obs I) : Obs I := (1/2:ℂ) • (1+S)
def minus (S : Obs I) : Obs I := (1/2:ℂ) • (1-S)
def binary (S : Obs I) (b : Bool) := if b then plus S else minus S

omit [Fintype I] in
theorem plus_herm (h : S.IsHermitian) : (plus S).IsHermitian := by
  unfold plus
  rw [IsHermitian,conjTranspose_smul,conjTranspose_add,h.eq,conjTranspose_one]
  simp

omit [Fintype I] in
theorem minus_herm (h : S.IsHermitian) : (minus S).IsHermitian := by
  unfold minus
  rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,h.eq,conjTranspose_one]
  simp

theorem plus_square (h : S*S=1) : plus S * plus S = plus S := by
  rw [plus,smul_mul_assoc,mul_smul_comm,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one,h]
  module

theorem minus_square (h : S*S=1) : minus S * minus S = minus S := by
  rw [minus,smul_mul_assoc,mul_smul_comm,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,h]
  module

theorem binary_complete (h : S.IsHermitian) (k : S*S=1) : Complete (binary S) := by
  rw [Complete,Fintype.sum_bool]
  simp only [binary,if_true,Bool.false_eq_true,if_false,(plus_herm h).eq,
    (minus_herm h).eq,plus_square k,minus_square k]
  unfold plus minus
  module

omit [Fintype I] in
theorem binary_cost (h : Across e e S) : Simple e (fun _ => 0) (binary S) := by
  intro l i j n
  rw [zero_add]
  by_contra g
  have y := (Across.one e).entry g
  cases l <;> simp [binary,plus,minus,h.entry g,y] at n

theorem binary_allowed (h : S.IsHermitian) (k : S*S=1) (c : Across e e S) :
    Instrument e (table (binary S) id) :=
  instrument_of_columns _ (binary_cost c) (binary_complete h k)

theorem binary_mean (h : S.IsHermitian) (k : S*S=1) (M : Obs I) :
    trace (act (table (binary S) id true) M) -
      trace (act (table (binary S) id false) M) = trace (M*S) := by
  simp only [table_action,Fintype.sum_bool,id_eq,if_true,Bool.true_eq_false,
    Bool.false_eq_true,if_false,zero_add,add_zero,binary,(plus_herm h).eq,(minus_herm h).eq]
  rw [trace_mul_comm (plus S*M),trace_mul_comm (minus S*M),← Matrix.mul_assoc,
    ← Matrix.mul_assoc,plus_square k,minus_square k,← trace_sub,← Matrix.sub_mul,
    show plus S-minus S = S by unfold plus minus; module,trace_mul_comm]

def twin (e : I → ℝ) (x : I × I) := e x.1+e x.2

theorem two_labels (e : I → ℝ) {u : I → ℂ} (p : Phases u) :
    Instrument (twin e) (table (binary (swivel u)) id) :=
  binary_allowed (twist_herm u) (twist_unit p) (fun _ _ h => twist_conserves u e _ _ h)

end ClockFlow.Meter
