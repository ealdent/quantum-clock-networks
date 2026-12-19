import Formal.ClockOffsetTrial

/-!
Transport preserves orthogonality to the intended device
on every flag, including the readout branch.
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

variable (A B : Family (ZMod d) X) (q : Profile) (j : ZMod d)

theorem orth_pointer (t k : ZMod d) (h : j ≠ 0) :
    dot (signal A B t k) (signal A B t (j+k)) = 0 := by
  rw [signal,signal,product_dot]
  simp [dot,Meter.ket,h]

variable (v : Device d X → ℂ) (p : Choice d)

theorem orth_mode (l : Flags) (h : dot (initialState A B) v = 0) :
    dot (answer A B p l) (mode A B q v p l) = 0 := by
  by_cases w : valid l
  · rw [← intended,mode,dot_scale_r,dot_of_isometry _ (carry_norm A B p l w),h,mul_zero]
  simp [answer,w,dot]

theorem orth_trial (z w : Policy d) (h : dot (initialState A B) v = 0) :
    dot (encode A B z) (trial A B q v w) = 0 := by
  rw [split_dot]
  refine sum_eq_zero fun s _ => sum_eq_zero fun l _ => ?_
  rw [solution,trial_row,Pi.smul_apply,dot_scale_l,dot_scale_r,orth_mode A B q v s l h,
    mul_zero,mul_zero]

theorem mode_mass (hv : weight v = 1) : ∑ l, weight (mode A B q v p l) = q.size := by
  rw [flags_sum]
  simp only [mode,smul_mass,Complex.normSq_ofReal]
  have a (l : Flags) (w : valid l) : weight (carry A B p l v) = 1 :=
    (carry_norm A B p l w v).trans hv
  rw [a start (Or.inl rfl),a onlyA (Or.inl rfl),a onlyB (Or.inl rfl),a both (Or.inl rfl),
    a stored (Or.inr ⟨rfl,rfl⟩)]
  simp [Profile.coeff,start,onlyA,onlyB,both,stored,Profile.size]
  ring

theorem trial_mass (z : Policy d) (hv : weight v = 1) : weight (trial A B q v z) = weight z * q.size := by
  rw [mass_split]
  simp only [trial_row,Pi.smul_apply,smul_mass,← mul_sum,mode_mass A B q v _ hv,← sum_mul]
  rfl

end ClockNetwork.Offset
