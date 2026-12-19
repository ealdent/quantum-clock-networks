import Formal.ClockOffsetTrial

/-!
An initial pointer error is orthogonal to the intended
record on every flag, including the readout branch.
Its total squared norm is the profile mass for unit inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection Witness

theorem smul_mass (z : ℂ) (u : X → ℂ) : weight (z • u) = Complex.normSq z * weight u := by
  simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]

variable (A B : Family (ZMod d) X) (q : Profile) (j : ZMod d) (p : Choice d)

theorem orth_pointer (t k : ZMod d) (h : j ≠ 0) :
    dot (signal A B t k) (signal A B t (j+k)) = 0 := by
  rw [signal,signal,product_dot]
  simp [dot,Meter.ket,h]

theorem orth_mode (l : Flags) (h : j ≠ 0) : dot (answer A B p l) (mode A B q j p l) = 0 := by
  rw [answer,mode,wrong,dot_scale_r]
  split
  · rw [orth_pointer A B j _ _ h,mul_zero]
  simp [dot]

theorem orth_trial (z w : Policy d) (h : j ≠ 0) :
    dot (encode A B z) (trial A B q j w) = 0 := by
  rw [split_dot]
  refine sum_eq_zero fun s _ => sum_eq_zero fun l _ => ?_
  rw [solution,trial_row,Pi.smul_apply,dot_scale_l,dot_scale_r,orth_mode A B q j s l h,
    mul_zero,mul_zero]

theorem mode_mass : ∑ l, weight (mode A B q j p l) = q.size := by
  rw [flags_sum]
  simp only [mode,smul_mass,Complex.normSq_ofReal]
  simp [wrong,Profile.coeff,valid,start,onlyA,onlyB,both,stored,signal_unit,Profile.size]
  ring

theorem trial_mass (z : Policy d) : weight (trial A B q j z) = weight z * q.size := by
  rw [mass_split]
  simp only [trial_row,Pi.smul_apply,smul_mass,← mul_sum,mode_mass,← sum_mul]
  rfl

end ClockNetwork.Offset
