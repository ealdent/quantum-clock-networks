import Formal.ClockScheduleGapGram

/-!
The loss of squared modulus from perfect alignment equals half the sum of squared distances between the relative phases at all pairs of dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}


def relative (z : I → J → ℂ) (i j : J) (k : I) := z k i * conj (z k j)

def spread (z : I → J → ℂ) (i j : J) :=
  (Fintype.card I:ℝ)^2 - ‖gram z i j‖^2

omit [Fintype I] [Fintype J] in
theorem unit (h : Units z) (i j : J) (x : I) : ‖relative z i j x‖ = 1 := by
  rw [relative,norm_mul,Complex.norm_conj,h x i,h x j,mul_one]

omit [Fintype J] in
theorem variance (h : Units z) (i j : J) :
    2*spread z i j = ∑ x, ∑ y, ‖relative z i j x - relative z i j y‖^2 := by
  have a (x y : I) : ‖relative z i j x - relative z i j y‖^2 =
      2-2*(relative z i j x * conj (relative z i j y)).re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,unit h,unit h]
    ring
  simp only [a]
  simp only [relative,spread,expansion,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  ring

omit [Fintype J] in
theorem nonnegative (h : Units z) (i j : J) : 0 ≤ spread z i j := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [variance h]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem one {v : I → J → ℝ} (h : ∀ i j, 0 ≤ v i j) (i : I) (j : J) :
    v i j ≤ ∑ x, ∑ y, v x y :=
  (single_le_sum (f:=v i) (fun _ _ => h i _) (mem_univ j)).trans
    (single_le_sum (f:=fun x => ∑ y, v x y)
      (fun _ _ => sum_nonneg fun _ _ => h _ _) (mem_univ i))

omit [Fintype J] in
theorem individual (h : Units z) (i j : J) (x y : I) :
    ‖relative z i j x - relative z i j y‖^2 ≤ 2*spread z i j := by
  rw [variance h]
  exact one (v:=fun a b => ‖relative z i j a - relative z i j b‖^2)
    (fun _ _ => sq_nonneg _) x y

end ClockNetwork.ScheduleGap
