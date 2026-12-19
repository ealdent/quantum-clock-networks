import Formal.ClockReadoutBell

/-!
Optimize the two receiver axes within this family. Any size at least four
has a strictly positive violation. At six sites the exact excess over
two is five twenty-fourths of the difference between √5 and two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

def radial (p r : ℝ) := Real.sqrt (p^2 + r^2)

theorem radial_sq (p r : ℝ) : radial p r ^ 2 = p^2 + r^2 :=
  Real.sq_sqrt (by positivity)

theorem radial_pos {p : ℝ} (a : 0 < p) (r : ℝ) : 0 < radial p r :=
  Real.sqrt_pos.mpr (by positivity)

def align {p : ℝ} (a : 0 < p) (r : ℝ) : Axes where
  c := r / radial p r
  s := p / radial p r
  unit := by
    rw [div_pow,div_pow,← add_div,radial_sq,add_comm,div_self (by positivity)]

theorem maximum (v : Axes) (p r : ℝ) : v.c * r + v.s * p ≤ radial p r := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have h := congrArg (fun t => t * (p^2+r^2)) v.unit
  dsimp only at h
  nlinarith [sq_nonneg (v.c*p-v.s*r)]

theorem aligned {p : ℝ} (a : 0 < p) (r : ℝ) :
    (align a r).c * r + (align a r).s * p = radial p r := by
  have k := radial_pos a r
  simp only [align]
  field_simp
  linarith [radial_sq p r]

theorem first_pos {n : ℕ} (a : 2 < n) : 0 < oneP n := by
  have d := Nat.choose_pos (show 3 ≤ n by omega)
  unfold oneP casesCount; positivity

theorem second_pos {n : ℕ} (a : 3 < n) : 0 < twoP n := by
  have d := Nat.choose_pos (show 3 ≤ n-1 by omega)
  unfold twoP casesCount; positivity

def best (n : ℕ) [Fact (2 < n)] := align (first_pos (n:=n) Fact.out) (twoP n)

def peak (n : ℕ) := 2 * (1 - oneP n + radial (oneP n) (twoP n))

theorem best_score (n : ℕ) [Fact (2 < n)] : result (best n) n = peak n := by
  rw [result,peak,best,add_assoc,aligned]

theorem best_in_family (n : ℕ) (v : Axes) : result v n ≤ peak n := by
  rw [result,peak,add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (maximum ..)) (by norm_num)

theorem violation {n : ℕ} (h : 3 < n) : 2 < peak n := by
  have b := second_pos h
  have a := first_pos (n:=n) (by omega)
  have l := radial_pos a (twoP n)
  have t : oneP n < radial (oneP n) (twoP n) := by
    nlinarith [radial_sq (oneP n) (twoP n),sq_pos_of_pos b]
  unfold peak; linarith

theorem six : peak 6 = 2 + 5/24*(Real.sqrt 5 - 2) := by
  have p : oneP 6 = 5/24 := by norm_num [oneP,casesCount,Nat.choose]
  have r : twoP 6 = 5/48 := by norm_num [twoP,casesCount,Nat.choose]
  have a : radial (oneP 6) (twoP 6) = 5/48 * Real.sqrt 5 := by
    have b := radial_pos (first_pos (n:=6) (by decide)) (twoP 6)
    apply (sq_eq_sq₀ b.le (by positivity)).mp
    rw [radial_sq,p,r,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [peak,a,p]
  ring

end ClockNetwork.Fresh
