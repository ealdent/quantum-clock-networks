import Formal.ClockLogScale

/-!
A radial trial has amplitude h(k) on records with k occupied sites.
The first and second moments sum in closed form, weighted by the
k records at each nonempty level.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle

def triangles (m : ℕ) : ℝ := (m:ℝ) * (m+1) / 2
def firstMoment (m : ℕ) := ∑ k ∈ range (m+1), (k:ℝ) * height k
def squareMoment (m : ℕ) := ∑ k ∈ range (m+1), (k:ℝ) * height k ^ 2

theorem first_formula {m : ℕ} (p : 0 < m) :
    firstMoment m = triangles m * height m - (triangles m - 1)/2 := by
  induction m, p using Nat.le_induction with
  | base => norm_num [firstMoment,triangles,sum_range_succ,height_one]
  | succ m p ih =>
    rw [firstMoment,sum_range_succ,← firstMoment,ih,step p,triangles,triangles,Nat.cast_succ]
    have h : (m:ℝ) ≠ 0 := by positivity
    field_simp; ring

theorem square_formula {m : ℕ} (p : 0 < m) :
    squareMoment m = triangles m * height m ^ 2 -
      (triangles m - 1/2)*height m + (triangles m + m - 1)/2 := by
  induction m, p using Nat.le_induction with
  | base => norm_num [squareMoment,triangles,sum_range_succ,height_one]
  | succ m p ih =>
    rw [squareMoment,sum_range_succ,← squareMoment,ih,step p,triangles,triangles,Nat.cast_succ]
    have h : (m:ℝ) ≠ 0 := by positivity
    field_simp; ring

theorem square_pos {m : ℕ} (p : 0 < m) : 0 < squareMoment m := by
  have d := single_le_sum (s:=range (m+1)) (f:=fun k : ℕ => (k:ℝ) * height k ^ 2)
    (fun k _ => by positivity) (mem_range.mpr (by omega : 1 < m+1))
  simp only [Nat.cast_one,height_one,one_pow,one_mul] at d
  exact zero_lt_one.trans_le d

theorem triangles_eq (n : ℕ) : triangles (n-1) = Circle.multiplicity n - 1 := by
  by_cases h : n = 0
  · subst n; norm_num [triangles,Circle.multiplicity]
  rw [triangles,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Circle.multiplicity]
  nlinarith [choose_two n]

def normFactor (n : ℕ) := squareMoment (n-1)
def chargeFactor (n : ℕ) := 2 * height (n-1) - 1
def expenseRatio (n : ℕ) := chargeFactor n / normFactor n

theorem norm_pos {n : ℕ} (p : 2 < n) : 0 < normFactor n :=
  square_pos (by omega)

theorem charge_pos {n : ℕ} (p : 2 < n) : 0 < chargeFactor n := by
  rw [chargeFactor]
  linarith [one_le (show 0 < n-1 by omega)]

end ClockNetwork.Layer
