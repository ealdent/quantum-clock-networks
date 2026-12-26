import Formal.ClockOffsetReadout

/-!
Adding the second setting to the stored difference recovers
the first policy. Discarding that setting can erase every
trace of the intervention from the pointer distribution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d)
def decoded (u : Space d X → ℂ) (x : ZMod d) := ∑ y, observed u y (x-y)
def flat (d : ℕ) : Source d := fun _ => amp d

theorem flat_unit : weight (flat d) = 1 := by
  simp only [weight,flat,amp_unit,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast NeZero.ne d)

theorem ket_unit (x : ZMod d) : weight (Meter.ket x) = 1 := picked _ (some x) flat_unit

theorem decoded_law (h : weight ψ = 1) (x : ZMod d) :
    decoded (prepare A B φ ψ) x = Complex.normSq (φ x)/5 := by
  simp only [decoded,reading,sub_add_cancel,← sum_div,← mul_sum]
  rw [show ∑ y, Complex.normSq (ψ y) = 1 from h,mul_one]

theorem done (f : weight φ = 1) (h : weight ψ = 1) :
    ∑ x, decoded (prepare A B φ ψ) x = 1/5 := by
  simp only [decoded_law A B φ ψ h,← sum_div]
  rw [show ∑ x, Complex.normSq (φ x) = 1 from f]

theorem visible (h : weight ψ = 1) (x z : ZMod d) :
    decoded (prepare A B (Meter.ket x) ψ) z = if x=z then 1/5 else 0 := by
  rw [decoded_law _ _ _ _ h]
  by_cases e : x=z <;> simp [Meter.ket,e]

theorem only_pointer (x m : ZMod d) :
    receipt (prepare A B (Meter.ket x) ψ) m = Complex.normSq (ψ (x-m))/5 := by
  rw [receipt,sum_eq_single (x-m)]
  · simp [reading,Meter.ket]
  · intro y _ n
    have k : x ≠ m+y := fun g => n (by rw [g,add_sub_cancel_left])
    simp [reading,Meter.ket,k]
  simp

theorem hides (x m : ZMod d) :
    receipt (prepare A B (Meter.ket x) (flat d)) m = (1/d)/5 := by
  rw [only_pointer,flat,amp_unit]

theorem detects (x y m : ZMod d) :
    receipt (prepare A B (Meter.ket x) (Meter.ket y)) m =
      if x-y=m then 1/5 else 0 := by
  rw [only_pointer]
  have h : y=x-m ↔ x-y=m := by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add,add_comm,eq_comm]
  by_cases k : x-y=m
  · simp [Meter.ket,h.mpr k]
  simp [k,Meter.ket,mt h.mp k]

end ClockNetwork.Offset
