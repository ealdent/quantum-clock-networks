import Formal.ClockOrderLocal
import Formal.ClockPayloadAxes

/-!
The order Bell experiment. Measure a parity sign or a local reversal at
the first lab, and two real combinations at the second. The two Fourier
components of the score are diagonal and simultaneous reversal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate
open Readout
variable (S : Split n) (v : Fresh.Axes)

def left (b : Bool) : Bell.Block (Point n q) where
  perm := flip S false
  a z := if b then 0 else sign S false z
  b _ := if b then 1 else 0
  twice := flip_twice S false
  unit z := by cases b <;> simp [sign_unit]
  fixed _ := rfl
  cancel _ := by cases b <;> simp

def right (b : Bool) : Bell.Block (Point n q) where
  perm := flip S true
  a z := v.c * sign S true z
  b _ := if b then -v.s else v.s
  twice := flip_twice S true
  unit z := by cases b <;> simp [mul_pow,sign_unit,v.unit]
  fixed _ := rfl
  cancel z := by rw [anti,mul_neg,add_neg_cancel,mul_zero]

theorem independent (l r : Bool) :
    Bell.Independent (left (q:=q) S l) (right S v r) := by
  refine ⟨commute S,fun z => ?_,fun z => rfl,fun z => ?_,fun z => rfl⟩
  · exact congrArg (v.c * ·) (preserves S false z).diagonal
  exact congrArg (fun s => if l then (0:ℝ) else s) (preserves S true z).diagonal

def setup [NeZero q] : Bell.Experiment (Point n q) where
  A b := Bell.test (left S b)
  B b := Bell.test (right S v b)
  commute b r := Bell.together _ _ (independent S v b r)

def reverse (z : Point n q) := flip S true (flip S false z)
def parity (z : Point n q) := sign S false z * sign S true z

variable (u : Vector n q)
def atRow (z : Point n q) (a b : Bool) := (left S a).op ((right S v b).op u) z

theorem combine (z : Point n q) :
    atRow S v u z false false + atRow S v u z false true +
    atRow S v u z true false - atRow S v u z true true =
    2 * ((v.c * parity S z : ℝ) * u z + v.s * u (reverse S z)) := by
  simp only [atRow,Bell.Block.value,left,right,parity,reverse,Bool.false_eq_true,if_true,if_false,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_zero]
  ring

variable [NeZero q]

def signs := ∑ z, parity S z * Complex.normSq (u z)
def overlap := ∑ z, (conj (u z) * u (reverse S z)).re

theorem score :
    Bell.score (setup S v) u = 2 * (v.c * signs S u + v.s * overlap S u) := by
  have k (l r : Bool) : Bell.corr (setup S v) u l r =
      ∑ z, (conj (u z) * atRow S v u z l r).re := by
    rw [Bell.corr,Bell.avg,dot,Complex.re_sum]; rfl
  rw [Bell.score,Bell.chsh,k,k,k,k,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,
    signs,overlap,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Complex.add_re,← Complex.add_re,← Complex.sub_re,← mul_add,← mul_add,
    ← mul_sub,combine,mul_left_comm,mul_add,mul_left_comm (conj _),
    mul_comm (conj (u a)) (u a),Complex.mul_conj,mul_left_comm (conj _),
    ← Complex.ofReal_mul]
  simp [Complex.mul_re,mul_assoc]

end ClockNetwork.OrderBell
