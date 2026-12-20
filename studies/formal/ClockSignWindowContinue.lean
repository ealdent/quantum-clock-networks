import Formal.ClockSignWindowPhase

/-!
Continue the list phases to all nonnegative dates. A shift by the first nonzero lag multiplies the phase by a constant, so every local phase test repeats.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def repeatPhase (t : ℕ) (a : ℂ) (c : ℕ → ℂ) (i : ℕ) :=
  a^(i/t) * c (i%t)

theorem repeats (h : 0 < t) (i : ℕ) :
    repeatPhase t a c (i+t) = a * repeatPhase t a c i := by
  rw [repeatPhase,repeatPhase,Nat.add_div_right _ h,Nat.add_mod_right,pow_succ',
    mul_assoc]

theorem unit_repeat (e : Complex.normSq a = 1) (w : ∀ i, Complex.normSq (c i) = 1)
    (i : ℕ) : Complex.normSq (repeatPhase t a c i) = 1 := by
  rw [repeatPhase,Complex.normSq_mul,map_pow,e,w,one_pow,mul_one]

theorem on_prefix (h : 0 < t) (q : ∀ i, i+t < n → c (i+t) = a*c i) :
    ∀ i < n, repeatPhase t a c i = c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k
    rcases lt_or_ge i t with l|l
    · rw [repeatPhase,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,pow_zero,one_mul]
    conv_lhs => rw [← Nat.sub_add_cancel l]
    rw [repeats h,ih _ (by omega) (by omega),← q _ (by omega),Nat.sub_add_cancel l]

def Ratios (c : ℕ → ℂ) (i j : ℕ) := conj (c i) * c (i+j)

theorem period (w : ∀ i, c (i+t) = a*c i) (e : Complex.normSq a = 1)
    (i j : ℕ) : Ratios c (i+t) j = Ratios c i j := by
  rw [Ratios,add_right_comm,w,w,map_mul,mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self,e,Complex.ofReal_one,one_mul,Ratios]

theorem reduce (h : 0 < t) (w : ∀ i, c (i+t) = a*c i)
    (e : Complex.normSq a = 1) (i j : ℕ) :
    Ratios c i j = Ratios c (i%t) j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i t with l|l
    · rw [Nat.mod_eq_of_lt l]
    conv_lhs => rw [← Nat.sub_add_cancel l]
    rw [period w e,ih _ (by omega)]
    have m := Nat.add_mod_right (i-t) t
    rw [Nat.sub_add_cancel l] at m
    rw [← m]

end ClockNetwork.SignWindow
