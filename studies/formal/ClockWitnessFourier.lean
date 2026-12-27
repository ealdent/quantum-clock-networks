import Formal.ClockSelectorCalibration

/-!
Tags are unnormalized memory vectors, one for each possible
reading. Their norms already include the probabilities of
the ticks. Use the same unitary Fourier transform as the banks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

def tone (d : ℕ) [NeZero d] : Family (ZMod d) (ZMod d) := ⟨four, four_orth⟩

abbrev Tags (d : ℕ) (Y : Type) := ZMod d → Y → ℂ
def mass (w : Tags d Y) := ∑ t, weight (w t)
def change (w : Tags d Y) (q : ZMod d) := expand w (four q)
def recover (w : Tags d Y) (t : ZMod d) := expand w (four (-t))

variable (w : Tags d Y)
omit [Fintype Y] in
theorem rewind : recover (change w) = w := by
  funext t y
  change (∑ q, four (-t) q * ∑ i, four q i * w i y) = w t y
  simp only [mul_sum]
  rw [sum_comm]
  have h (i : ZMod d) : ∑ q, four (-t) q * (four q i * w i y) =
      (if t = i then 1 else 0)*w i y := by
    rw [← four_orth,dot,sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [four_neg,four_flip q i,mul_assoc]
  simp [h]

omit [Fintype Y] in
theorem forward : change (recover w) = w := by
  funext t y
  change (∑ q, four t q * ∑ i, four (-q) i * w i y) = w t y
  simp only [mul_sum]
  rw [sum_comm]
  have h (i : ZMod d) : ∑ q, four t q * (four (-q) i * w i y) =
      (if i = t then 1 else 0)*w i y := by
    rw [← four_orth,dot,sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [four_neg,four_flip q i,← mul_assoc,mul_comm (four t q)]
  simp [h]

theorem fourier_mass : mass (change w) = mass w := by
  have h (y : Y) : (fun q => change w q y) =
      expand (tone d).vec (fun i => w i y) := by
    funext q
    exact sum_congr rfl (fun i _ => by rw [four_flip q i,mul_comm];rfl)
  have k (y : Y) : weight (fun q => change w q y) = weight (fun i => w i y) := by
    rw [h]
    apply Complex.ofReal_injective
    rw [← dot_self,← dot_self,Family.coordinates]
  rw [mass,mass]
  simp only [weight]
  rw [sum_comm,sum_comm (f:=fun i y => Complex.normSq (w i y))]
  exact sum_congr rfl fun y _ => k y

theorem inverse_mass : mass (recover w) = mass w := by
  rw [← fourier_mass (recover w),forward]

end ClockNetwork.Witness
