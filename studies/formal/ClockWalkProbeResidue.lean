import Formal.ClockUnitaryAverageActions
import Mathlib.Data.ZMod.Basic

/-!
A witness for Gaussian-integer amplitudes. Evaluation at i = 2 in the five-element field is compatible with multiplication, since 2² = −1 there. A nonzero residue certifies a squared magnitude at least one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}

def Rep (z : ℂ) (a : ZMod 5) :=
  ∃ m n : ℤ, z = (m:ℂ) + n*Complex.I ∧ a = (m:ZMod 5) + 2*n

theorem integer (m : ℤ) : Rep m m := by
  exact ⟨m,0,by simp,by simp⟩

theorem imaginary : Rep Complex.I 2 := by
  exact ⟨0,1,by simp,by simp⟩

theorem Rep.add (u : Rep x a) (v : Rep y b) : Rep (x+y) (a+b) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  obtain ⟨p,q,rfl,rfl⟩ := v
  refine ⟨m+p,n+q,?_,?_⟩ <;> push_cast <;> ring

theorem Rep.neg (u : Rep x a) : Rep (-x) (-a) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  refine ⟨-m,-n,?_,?_⟩ <;> push_cast <;> ring

theorem Rep.mul (u : Rep x a) (v : Rep y b) : Rep (x*y) (a*b) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  obtain ⟨p,q,rfl,rfl⟩ := v
  refine ⟨m*p-n*q,m*q+n*p,?_,?_⟩ <;> push_cast
  · linear_combination (n:ℂ)*q * Complex.I_sq
  have h : (5:ZMod 5) = 0 := by decide
  linear_combination (n:ZMod 5)*q * h

theorem Rep.bound (u : Rep x a) (w : a ≠ 0) : 1 ≤ Complex.normSq x := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  have v : 1 ≤ m*m+n*n := by
    by_cases e : m = 0
    · have g : n ≠ 0 := by intro h; exact w (by simp [e,h])
      rcases lt_or_gt_of_ne g with j|j
      · nlinarith [show n ≤ -1 by omega]
      nlinarith [show 1 ≤ n by omega]
    rcases lt_or_gt_of_ne e with j|j
    · nlinarith [show m ≤ -1 by omega]
    nlinarith [show 1 ≤ m by omega]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,add_zero,zero_add]
  exact_mod_cast v

end ClockNetwork.WalkProbe
