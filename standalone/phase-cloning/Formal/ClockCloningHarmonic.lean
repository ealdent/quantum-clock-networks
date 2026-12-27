import Formal.ClockCloningColumns
import Formal.RingHaar

/-!
Uniform continuous phase on the circle. Orthogonality holds for
ordinary integer differences. In particular equal residues do not
identify different shifts of a cloning operation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

def mode (n : ℤ) (z : Circle) : ℂ := ↑(z^n)

@[fun_prop] theorem mode_continuous (n : ℤ) : Continuous (mode n) := by
  unfold mode
  fun_prop

theorem mode_mul (m n : ℤ) (z : Circle) :
    mode m z * mode n z = mode (m+n) z := by
  rw [mode,mode,mode,zpow_add,Circle.coe_mul]

theorem conjugate (n : ℤ) (z : Circle) : conj (mode n z) = mode (-n) z := by
  rw [mode,mode,zpow_neg,Circle.coe_inv_eq_conj]

theorem integral_mode (n : ℤ) :
    (∫ z, mode n z ∂RingHaar.uniform) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · simp [h,mode]
  rw [if_neg h]
  obtain ⟨p,t⟩ := RingHaar.distinguish n h
  have eq := integral_mul_left_eq_self (μ:=RingHaar.uniform) (mode n) p
  simp only [mode,mul_zpow,Circle.coe_mul,integral_const_mul] at eq
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,eq,sub_self] :
    ((p^n:Circle) - (1:ℂ)) * (∫ z, (↑(z^n : Circle):ℂ) ∂RingHaar.uniform) = 0)).resolve_left
    (sub_ne_zero.mpr (fun e => t (Circle.coe_eq_one.mp e)))

theorem mode_pair (m n : ℤ) (u v : ℂ) :
    (∫ z, (u * mode m z) * conj (v * mode n z) ∂RingHaar.uniform) =
      if m = n then u * conj v else 0 := by
  have e (z : Circle) :
      u * mode m z * conj (v * mode n z) = (u * conj v)*mode (m-n) z := by
    rw [map_mul,conjugate,sub_eq_add_neg,← mode_mul]
    ring
  simp only [e,integral_const_mul,integral_mode,sub_eq_zero,mul_ite,mul_one,mul_zero]

end ClockNetwork.Cloning
