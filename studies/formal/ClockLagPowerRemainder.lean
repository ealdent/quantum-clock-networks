import Formal.ClockLagPowerExtract

/-!
At fixed width the high powers of the signed polynomial have a uniform bound. Only the width enters the constant, even if the measurement and ticket distribution change with the window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial

def angle (i : ℕ) := Real.arccos (1 - sample i)

theorem site (i : ℕ) : 0 < BlindCost.scale (angle i) ∧ PortRead.gain (angle i) = sample i := by
  have a : 0 < sample i := pow_pos (by norm_num) _
  have b : sample i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have r : angle i ∈ Set.Ioo (0:ℝ) π :=
    ⟨Real.arccos_pos.mpr (by linarith),
      (Real.arccos_le_pi_div_two.mpr (by linarith)).trans_lt (by linarith [Real.pi_pos])⟩
  refine ⟨BlindCost.scale_pos r,?_⟩
  rw [PortRead.gain,angle,Real.cos_arccos (by linarith) (by linarith)]
  ring

def price (N k : ℕ) :=
  ∑ i ∈ Finset.range (N+1), |(filterPoly N k).coeff i| * (2/BlindCost.scale (angle i))

def budget (N : ℕ) := 1 + ∑ k ∈ Finset.range (N+1), price N k

theorem nonnegative (N k : ℕ) : 0 ≤ price N k :=
  sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (div_nonneg zero_le_two (site i).1.le)

theorem positive (N : ℕ) : 0 < budget N :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => nonnegative N i)

theorem bounded_coeff (y : Bounded f) (h : p ∈ Set.Icc (0:ℝ) 1) (N k : ℕ) :
    |skew p * coeff N k f p| ≤ price N k := by
  rw [coeff,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have b := y p h (angle i)
  obtain ⟨a,g⟩ := site i
  rw [curve,g,abs_mul,abs_of_pos a] at b
  exact (le_div_iff₀' a).mpr b

theorem tail (r : Terms N f) (y : Bounded f) (h : p ∈ Set.Icc (0:ℝ) 1)
    (d : u ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    |skew p * f p u - skew p * part N k f p u| ≤ budget N * u^k := by
  rw [← mul_sub,recover r p u,part,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ∑ j ∈ Finset.range (N+1), price N j ≤ budget N from
      le_add_of_nonneg_left zero_le_one) (pow_nonneg d.1 k))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · rw [sub_self,mul_zero,abs_zero]
    exact mul_nonneg (nonnegative _ _) (pow_nonneg d.1 _)
  next a =>
    rw [sub_zero,← mul_assoc,abs_mul,abs_of_nonneg (pow_nonneg d.1 _)]
    exact mul_le_mul (bounded_coeff y h N j)
      (pow_le_pow_of_le_one d.1 d.2 (le_of_not_gt a)) (pow_nonneg d.1 _) (nonnegative _ _)

end ClockNetwork.LagPower
