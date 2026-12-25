import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace Silent

/-- Absorption and emission weights without a specified time coordinate.
    The reference mixture uses unnormalized probabilities 1 and r. -/
theorem balance (r f a : ℝ) (fixed : f+r*(1-a)=r) : f=r*a := by
  linarith

theorem no_click (r f a : ℝ) (pr : 0 < r)
    (fixed : f+r*(1-a)=r) (quiet : f=0) : a=0 := by
  have h : r*a=0 := by linarith [balance r f a fixed]
  exact (mul_eq_zero.mp h).resolve_left pr.ne'

/-- The magnitude of the biased excess for ANY two-answer detector
    test. b and d are the probabilities of this test together with
    leakage across the field sectors. -/
theorem record (r a u v b d : ℝ) (pr : 0 < r)
    (hb : 0 ≤ b) (hb' : b ≤ r*a) (hd : 0 ≤ d) (hd' : d ≤ a)
    (fixed : u+r*v = (u-b+r*d)*(1+r)) :
    |u-v| ≤ (1+r)*a := by
  have id : r*(u-v) = (1+r)*(b-r*d) := by linarith
  have hi : b-r*d ≤ r*a := by nlinarith only [hb',mul_nonneg pr.le hd]
  have lo : -(r*a) ≤ b-r*d := by
    nlinarith only [hb,mul_le_mul_of_nonneg_left hd' pr.le]
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+r by linarith)
  have h2 := mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+r by linarith)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ pr
    linarith only [id,h2]
  · apply le_of_mul_le_mul_left _ pr
    linarith only [id,h1]

theorem defect (r f a e : ℝ) (h : |f+r*(1-a)-r| ≤ (1+r)*e) :
    |f-r*a| ≤ (1+r)*e := by
  rwa [show f-r*a=f+r*(1-a)-r by ring]

theorem support (lo hi a f t : ℝ) (positive : 0 < lo) (nonneg : 0 ≤ a)
    (lower : lo*t ≤ f) (upper : a ≤ hi*t) (ht : 0 ≤ t)
    (silent : f=0) : a=0 := by
  have z : t=0 := le_antisymm (le_of_not_gt (fun p => by
    linarith only [lower,silent,mul_pos positive p])) ht
  rw [z,mul_zero] at upper
  exact le_antisymm upper nonneg

/-- Rate-free comparison when one full energy doublet is erased.
    u is the lower-level probability, v is the upper. -/
theorem erase (u v r : ℝ) (lower : u+v=1) (temp : v=r*u) :
    r*u=(1+r)*(u*v) := by
  have h : (1+r)*u=1 := by linarith
  rw [← mul_assoc,h,one_mul,temp]

#print axioms balance
#print axioms no_click
#print axioms record
#print axioms defect
#print axioms support
#print axioms erase
end Silent
