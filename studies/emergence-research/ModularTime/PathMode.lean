import ModularTime.DirectOptimum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Path with n edges and n+1 vertices. A positive mode gives the
spectral inequality for every real vector, including vectors with zeroes. -/
namespace ModularTime.Coordination.Path
open Real Finset
noncomputable section

def angle (n : ℕ) := π/((n:ℝ)+2)
def root (n : ℕ) := cos (angle n)
def mode (n i : ℕ) := sin (((i:ℝ)+1)*angle n)

variable {n i : ℕ}

theorem root_pos (hn : 0 < n) : 0 < root n := by
  have h : (2:ℝ) < n+2 := by exact_mod_cast (by omega : 2 < n+2)
  apply cos_pos_of_mem_Ioo
  unfold angle
  constructor
  · linarith [div_pos pi_pos (show 0 < (n:ℝ)+2 by positivity), pi_pos]
  exact div_lt_div_of_pos_left pi_pos (by norm_num) h

theorem mode_pos (hi : i ∈ range (n+1)) : 0 < mode n i := by
  have h : (i:ℝ)+1 < n+2 := by
    rw [mem_range] at hi
    exact_mod_cast (by omega : i+1 < n+2)
  unfold mode angle
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h pi_pos]

theorem edge_members (hi : i ∈ range n) : i ∈ range (n+1) ∧ i+1 ∈ range (n+1) := by
  simp only [mem_range] at hi ⊢
  omega

private theorem last (n : ℕ) : mode n (n+1) = 0 := by
  unfold mode angle
  rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℝ)+1 = 2 by norm_num,
    mul_div_cancel₀ _ (show (n:ℝ)+2 ≠ 0 by positivity),sin_pi]

private theorem step (n i : ℕ) :
    mode n (i+1)+sin ((i:ℝ)*angle n) = 2*root n*mode n i := by
  unfold mode root
  rw [Nat.cast_add,Nat.cast_one,
    show ((i:ℝ)+1+1)*angle n = ((i:ℝ)+1)*angle n + angle n by ring, sin_add]
  have eq := sin_sub (((i:ℝ)+1)*angle n) (angle n)
  rw [show ((i:ℝ)+1)*angle n - angle n = i*angle n by ring] at eq
  rw [eq]
  ring

theorem eigen (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, (mode n (i+1)*f i + mode n i*f (i+1)) =
      2*root n*∑ i ∈ range (n+1), mode n i*f i := by
  have e : ∑ i ∈ range (n+1), (mode n (i+1)*f i + sin ((i:ℝ)*angle n)*f i) =
      2*root n*∑ i ∈ range (n+1), mode n i*f i := by
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← add_mul, step,mul_assoc]
  rw [sum_add_distrib, sum_range_succ, last, zero_mul, add_zero,
    sum_range_succ' (fun i => sin ((i:ℝ)*angle n)*f i)] at e
  simpa [mode,sum_add_distrib] using e

theorem equality (n : ℕ) :
    ∑ i ∈ range n, mode n i * mode n (i+1) =
      root n*∑ i ∈ range (n+1), mode n i ^ 2 := by
  have e := eigen n (mode n)
  simp only [sum_add_distrib,mul_comm (mode n (_+1)),← sq] at e
  linarith

theorem path_ceiling (n : ℕ) (y : ℕ → ℝ) :
    ∑ i ∈ range n, y i * y (i+1) ≤ root n*∑ i ∈ range (n+1), y i ^ 2 := by
  have e := eigen n (fun i => y i ^2 / mode n i)
  have b : ∑ i ∈ range (n+1), mode n i * (y i ^2 / mode n i) =
      ∑ i ∈ range (n+1), y i ^ 2 :=
    sum_congr rfl (fun _ h => mul_div_cancel₀ _ (mode_pos h).ne')
  rw [b] at e
  have a : 2*∑ i ∈ range n, y i*y (i+1) ≤
      2*root n*∑ i ∈ range (n+1), y i ^ 2 := by
    rw [← e,mul_sum]
    refine sum_le_sum (fun i h => ?_)
    obtain ⟨p,q⟩ := edge_members h
    have u := mode_pos p
    have v := mode_pos q
    field_simp
    nlinarith [sq_nonneg (mode n i*y (i+1)-mode n (i+1)*y i)]
  linarith

end
end ModularTime.Coordination.Path
