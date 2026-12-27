import Formal.ClockPhaseCodeMatch

/-!
The 28 ideal phase settings are the rows of a discrete Fourier
matrix after reordering the columns. Every nonconstant gap has
zero average on those rows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate

def tick (k : Fin 28) := (k.val:ℝ) * (2*Real.pi/28)

theorem cycle (d : ℤ) : rotation d (2*Real.pi/28) ^ (28:ℕ) = 1 := by
  rw [rotation,← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I d using 2
  push_cast
  ring

theorem nontrivial (d : ℤ) (h : d ≠ 0) (b : |d| < 28) :
    rotation d (2*Real.pi/28) ≠ 1 := by
  intro e
  obtain ⟨k,u⟩ := Complex.exp_eq_one_iff.mp e
  have y := congrArg Complex.im u
  rw [← mul_assoc,Complex.mul_I_im,Complex.mul_I_im,Complex.ofReal_re] at y
  have a : (d:ℝ) = k * 28 := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    norm_num [Complex.mul_re] at y
    linarith
  have x : d = k * 28 := by exact_mod_cast a
  rw [abs_lt] at b
  omega

theorem fourier (i j : Fin 28) (e : i ≠ j) :
    ∑ k, rotation (tone i-tone j) (tick k) = 0 := by
  let d := code i - code j
  have h := separated i j e
  let z := rotation d (2*Real.pi/28)
  have u (k : Fin 28) : rotation (tone i-tone j) (tick k) = z ^ k.val := by
    unfold z tick tone d
    rw [Density.power]
    unfold rotation
    push_cast
    congr 2
    ring
  have p : z ≠ 1 := nontrivial _ (sub_ne_zero.mpr h.1) h.2
  apply mul_left_cancel₀ (sub_ne_zero.mpr p)
  simp only [u]
  rw [Fin.sum_univ_eq_sum_range (fun i => z^i),mul_geom_sum,mul_zero,cycle,sub_self]

end ClockNetwork.PhaseCode
