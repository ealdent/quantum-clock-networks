import Formal.ClockResidentReceipt

/-! Both coordinates are ordinary measurement probabilities. Compare
a full string of sign readings with a proposed mask on separate
specimens. A mean of 61.7 percent also has a certified consequence. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset Axes
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R] (F : R → V n)
variable (h : 2 ≤ n) (hf : ∀ r, Supported plain (F r))
include h hf

theorem measure :
    deficit F * (4*Parity.mass F - deficit F) =
      4*(Parity.mass F)^2 - 2*(signs F)^2 := by
  rw [account F h hf,mul_pow,show q^2 = 1/2 from by rw [sq,q_sq]]
  ring

theorem interval (unit : Parity.mass F = 1) (b : R → Data n → Legal n) :
    (receipt F b - 1/(n:ℝ))^2 + 2*(signs F)^2 ≤ 4 := by
  have k := bound h F b hf
  rw [measure F h hf,unit] at k
  linarith

theorem name (unit : Parity.mass F = 1) (b : R → Data n → Legal n) :
    4*(exactMask F b - 1/(2*n:ℝ))^2 + 2*(signs F)^2 ≤ 4 := by
  have k := mask_bound F h hf b
  rw [measure F h hf,unit] at k
  linarith

theorem at_top (unit : Parity.mass F = 1) (top : signs F = 2*q)
    (b : R → Data n → Legal n) :
    exactMask F b = 1/(2*n:ℝ) ∧ receipt F b = 1/(n:ℝ) := by
  have t := name F h hf unit b
  rw [top,mul_pow,show q^2 = 1/2 from by rw [sq,q_sq]] at t
  exact ⟨by nlinarith,by rw [ideal h F b hf (by rw [top,unit,mul_one]),unit]⟩

omit h hf in
theorem six {R : Type} [Fintype R] (f : R → V 6) (valid : ∀ r, Supported plain (f r))
    (unit : Parity.mass f = 1)
    (rate : 0.617 ≤ (∑ i : Fin 6, Parity.plus (fixed i) f) / 6)
    (b : R → Data 6 → Legal 6) : receipt f b < 0.4066 := by
  have k := interval f (by decide) valid unit b
  have s : 1.404 ≤ signs f := by rw [frequencies,unit]; norm_num; linarith
  norm_num at k
  by_contra! x
  nlinarith

end ClockNetwork.Resident.Ring.Panel
