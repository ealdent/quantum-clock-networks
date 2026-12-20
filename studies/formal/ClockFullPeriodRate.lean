import Formal.ClockFullPeriodSchedule

/-!
The normalization is minus the minimum times the period length. The adjacent overlap has modulus at least one half, giving an explicit lower bound for the cycle readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

theorem mean (z : ℂ) (p : 0 < d) : ∑ i : Fin (d+1), mark z i = 0 := by
  have e := orthogonal one_pos p
  simp only [pow_one] at e
  simp only [mark,← mul_sum,← Complex.re_sum,← map_sum,e,← mul_sum,map_zero,mul_zero,
    Complex.zero_re]

theorem total (k : Fin (d+1)) (z : ℂ) (p : 0 < d) :
    mass k z = ((d+1:ℕ):ℝ) * (-mark z k) := by
  simp only [mass,raw,sum_sub_distrib,mean z p,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_neg,zero_sub]

theorem half (w : 0 < mass k z) (p : 2 ≤ d) (a : Complex.normSq z = 1) :
    1/2 ≤ radius k z := by
  have e := Complex.abs_re_le_norm (z * conj (BandClock.node k))
  rw [norm_mul,Complex.norm_conj,BandClock.unit,mul_one] at e
  rw [Complex.normSq_eq_norm_sq] at a
  have b : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  rw [b,abs_le] at e
  have l : -mark z k ≤ 2 := by unfold mark; linarith [e.1]
  rw [radius,le_div_iff₀ w,total _ _ (by omega)]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (d+1))]

theorem rate (w : 0 < mass k z) (p : 2 ≤ d) (a : Complex.normSq z = 1) :
    (1/2:ℝ)^(d+2) ≤ signal k z / 2 := by
  rw [signal,pow_succ]
  linarith [pow_le_pow_left₀ (by norm_num) (half w p a) (d+1)]

end ClockNetwork.FullPeriod
