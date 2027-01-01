import LapsePhaseGram
import Mathlib.Analysis.PSeries

/-! # A uniform matrix bound for all finite phase sums -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable (t : Turn) (i : Fin 3) (e : R)

theorem kernel_nonneg (z : ℤ) : 0 ≤ kernel z := by unfold kernel; positivity

theorem kernel_summable : Summable kernel := by
  have h : Summable (fun n : ℤ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have g : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp_all)
  refine Summable.of_nonneg_of_le kernel_nonneg (fun z => ?_) (h.add g)
  change kernel z ≤ 1/(z:ℝ)^2 + (if z = 0 then (1:ℝ) else 0)
  by_cases hz : z = 0
  · simp [hz,kernel]
  rw [if_neg hz,add_zero]
  have hp : (z:ℝ) ≠ 0 := by exact_mod_cast hz
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)

def ceiling := envelope t i e * ∑' z, kernel z

theorem ceiling_nonneg : 0 ≤ ceiling t i e :=
  mul_nonneg (envelope_nonneg _ _ _) (tsum_nonneg kernel_nonneg)

theorem row (n : ℕ) (S : Finset ℕ) :
    ∑ m ∈ S, |gram t i e n m| ≤ ceiling t i e := by
  have hj : Function.Injective (fun m : ℕ => (n:ℤ) - m) := by
    intro x y h
    dsimp at h
    omega
  refine (Finset.sum_le_sum fun m _ => gram_bound t i e n m).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (envelope_nonneg _ _ _)
  rw [← Finset.sum_image hj.injOn (f:=kernel)]
  exact kernel_summable.sum_le_tsum _ (fun z _ => kernel_nonneg z)

theorem bilinear (S : Finset ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ S, ∑ m ∈ S, b n * b m * gram t i e n m) ≤
      (∑ n ∈ S, b n ^ 2) * ceiling t i e := by
  let a n m := b n ^ 2 * |gram t i e n m|
  have hp (n m : ℕ) : 2 * (b n * b m * gram t i e n m) ≤ a n m + a m n := by
    unfold a
    rw [gram_symm _ _ _ m n]
    have hc := mul_le_mul_of_nonneg_right (sq_nonneg (|b n|-|b m|)) (abs_nonneg (gram t i e n m))
    rw [sub_sq,sq_abs,sq_abs] at hc
    have hh := le_abs_self (b n * b m * gram t i e n m)
    rw [abs_mul,abs_mul] at hh
    linarith only [hc,hh]
  have hh := Finset.sum_le_sum (s:=S) fun n _ =>
    Finset.sum_le_sum (s:=S) fun m _ => hp n m
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  have he : (∑ n ∈ S, ∑ m ∈ S, a m n) = ∑ m ∈ S, ∑ n ∈ S, a m n := Finset.sum_comm
  rw [he] at hh
  have hb : (∑ n ∈ S, ∑ m ∈ S, a n m) ≤ (∑ n ∈ S, b n ^ 2) * ceiling t i e := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    unfold a
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row t i e n S) (sq_nonneg _)
  linarith only [hh,hb]
#print axioms kernel_nonneg
#print axioms kernel_summable
#print axioms ceiling_nonneg
#print axioms row
#print axioms bilinear

end ADM.LapseShell.Phase
