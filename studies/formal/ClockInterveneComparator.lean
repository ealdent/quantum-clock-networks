import Formal.ClockInterveneBinary
import Mathlib.Data.Real.Sqrt

/-! Each observer compares a sensor with a meter at the same site.
Measure the symmetric / antisymmetric superpositions at energy one,
using a fair output at energies zero and two. No phase reference is
needed for the two local effects. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def sgn (b : Bool) : ℂ := if b then -1 else 1
def flip (i : Pair) : Pair := (!i.1,!i.2)

def compareEntry (i j : Pair) : ℂ :=
  if i.1 ≠ i.2 ∧ j = flip i then 1 else 0

def meter (r : Bool) (i j : Pair) : ℂ :=
  (diagOne i j + sgn r * compareEntry i j)/2

def scale : ℂ := (↑(Real.sqrt 2) : ℂ)/2

theorem scale_sq : scale * scale = 1/2 := by
  have a : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold scale
  linear_combination a/4

theorem scale_real : conj scale = scale := by simp [scale,map_ofNat]

def localFactors (r : Bool) (i k : Pair) : ℂ :=
  if i.1 = i.2 then (if k = i then 1 else 0)
  else if k = (false,true) then sgn (r && i.1) else 0

theorem factors (r : Bool) (i j : Pair) :
    ∑ k, localFactors r i k * conj (localFactors r j k) =
      diagOne i j + sgn r * compareEntry i j := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;>
    simp [localFactors,diagOne,sgn,compareEntry,flip]

theorem meter_pos (r : Bool) : Positive (meter r) := by
  refine ⟨Pair,inferInstance,fun i k => scale * localFactors r i k,?_⟩
  intro i j
  rw [meter,← factors,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,scale_real,mul_mul_mul_comm scale,scale_sq]
  ring

theorem meter_complete (i j : Pair) : meter false i j + meter true i j = diagOne i j := by
  simp only [meter,sgn,if_true,Bool.false_eq_true,if_false]
  ring

theorem meter_fixed (r : Bool) : Invariant energy (meter r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [meter,diagOne,compareEntry,flip,energy,sumLaw,charge] at *

def alice (i : Box) : Pair := (i.1.1,i.2.1)
def bob (i : Box) : Pair := (i.1.2,i.2.2)
def detector (r s : Bool) (i j : Box) := meter r (alice i) (alice j) * meter s (bob i) (bob j)
def agreement := detector false false + detector true true

theorem detector_pos (r s : Bool) : Positive (detector r s) :=
  times_pos (lift_pos (meter_pos r) alice) (lift_pos (meter_pos s) bob)

theorem both_diag (i j : Box) :
    diagOne (alice i) (alice j) * diagOne (bob i) (bob j) = diagOne i j := by
  rcases i with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases j with ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp [diagOne,alice,bob,ite_and]
  split_ifs <;> simp_all

theorem complete_detector :
    agreement + (detector false true + detector true false) = diagOne := by
  funext i j
  simp only [agreement,Pi.add_apply,detector]
  rw [← both_diag,← meter_complete,← meter_complete]
  ring

theorem binary_agree : Binary agreement := by
  refine ⟨plus_pos (detector_pos _ _) (detector_pos _ _),?_⟩
  rw [← complete_detector,add_sub_cancel_left]
  exact plus_pos (detector_pos _ _) (detector_pos _ _)

theorem local_total (i : Box) : whole i = energy (alice i) + energy (bob i) := by
  simp only [whole,energy,sumLaw,alice,bob]
  ring

theorem detector_fixed (r s : Bool) : Invariant whole (detector r s) := by
  intro i j h
  rw [local_total,local_total] at h
  by_cases e : energy (alice i) = energy (alice j)
  · have m : energy (bob i) ≠ energy (bob j) := by simpa [e] using h
    rw [detector,meter_fixed s _ _ m,mul_zero]
  rw [detector,meter_fixed r _ _ e,zero_mul]

end ClockNetwork.Intervene.PairTest
