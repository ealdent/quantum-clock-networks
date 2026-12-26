import Formal.ClockApparatusContrast
import Formal.ClockApparatusGuess

/-!
When the reference energy spread goes to zero, local
distinguishing advantage and excess guessing probability
vanish at least linearly. These are unconditional bounds.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Flag

variable (r : Reference Y) (a : ℝ) (φ ψ : Source d)
variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (s : SymmetricOp G) (g : a ≠ 0)
variable (η : ℝ) {b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ 1)
include s g h₀ h₁

theorem low_event {m : ℕ} [NeZero m] (Q : Meter m (Window d)) (t : permitted r a φ ψ P Q)
    (j : ZMod m) (x z y : ZMod d) :
    |impact (left P d) (right P d) η x z y b Q j| ≤ 2*b*radius η a r := by
  rw [affine _ _ _ _ _ _ h₀ h₁,abs_mul,abs_of_nonneg h₀,mul_comm 2,mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) h₀ <;>
    have p := abs_le.mp (small (x-y) η Q j r a φ ψ P s t g) <;>
    have q := abs_le.mp (small (z-y) η Q j r a φ ψ P s t g) <;> linarith only [p,q]

theorem low_guess (Q : Meter d (Window d)) (t : permitted r a φ ψ P Q) (y : ZMod d) :
    Flag.guess Q η (left P d) (right P d) y b ≤ 1/d + b*radius η a r := by
  have f : ∑ i, expect Q i (idle d) = 1 := by
    simp only [Flag.expect,← Complex.re_sum,Q.total,dot_self,Complex.ofReal_re,idle_unit]
  have h := sum_le_sum (s:=univ) fun i _ =>
    (abs_le.mp (small i η Q i r a φ ψ P s t g)).2
  rw [sum_sub_distrib,f,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  have n : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have u : Flag.chance Q η ≤ 1/d + radius η a r := by
    rw [Flag.chance]
    field_simp
    linarith only [h]
  rw [interpolates _ _ _ _ _ h₀ h₁]
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [mul_le_mul_of_nonneg_left u h₀]

end ClockNetwork.Apparatus
