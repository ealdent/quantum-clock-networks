import Formal.ClockSiteScore

/-!
A direct choice of axes. The first setting just reads the local
sign. This already works from five sites on. A second tilt covers
four. The formulas use all trials, including a fully blank ring.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open scoped Real
def straight (v : Fresh.Axes) : Directions := fun k => if k then v else ⟨1,0,by norm_num⟩

def tilt (c : ℝ) (h : c^2 ≤ 1) : Fresh.Axes :=
  ⟨c,√(1-c^2),by rw [Real.sq_sqrt (sub_nonneg.mpr h)]; ring⟩

def cosine (n : ℕ) := n / (2*((n:ℝ)-2))
def excess (n : ℕ) := singletonRate n * ((n:ℝ)-4)^2 / (2*(n-2))

omit [NeZero n] [Fact (2 < n)] in
section

theorem positive (d : 2 < n) : 0 < singletonRate n := by
  have a : 2 < (n:ℝ) := by exact_mod_cast d
  exact div_pos (by linarith) (volume_pos (by omega))

theorem admissible (d : 4 ≤ n) : (cosine n)^2 ≤ 1 := by
  rw [cosine,div_pow]
  have a : 4 ≤ (n:ℝ) := by exact_mod_cast d
  exact (div_le_iff₀ (sq_pos_of_pos (by linarith : (0:ℝ) < 2*(n-2)))).mpr
    (by nlinarith [mul_nonneg (show (0:ℝ) ≤ n-4 by linarith) (show (0:ℝ) ≤ 3*n-4 by linarith)])

def simple (n : ℕ) (d : 4 ≤ n) := straight (tilt (cosine n) (admissible d))

theorem straight_gain (n : ℕ) (v : Fresh.Axes) (b : ℝ) :
    gain n (straight v) b = (1-v.c) * (((n:ℝ)-2)*(b*(1+v.c)-(1-v.c))-4) := by
  have k : v.s^2 = 1-v.c^2 := by linarith [v.unit]
  simp only [gain,paired,straight,Bool.false_eq_true,if_false,if_true,k]
  ring

theorem noisy_value (d : 4 ≤ n) (b : ℝ) :
    predicted n (simple n d) b = 2 + singletonRate n * (1-cosine n) *
      (((n:ℝ)-2)*(b*(1+cosine n)-(1-cosine n))-4) := by
  rw [predicted,simple,straight_gain,← mul_assoc]
  rfl

theorem raw (d : 4 ≤ n) : predicted n (simple n d) 1 = 2 + excess n := by
  have a : 4 ≤ (n:ℝ) := by exact_mod_cast d
  have k : 0 < (n:ℝ)-2 := by linarith
  rw [noisy_value d 1,cosine,excess]
  field_simp
  ring

theorem five_up (d : 5 ≤ n) : 2 < predicted n (simple n (by omega)) 1 := by
  rw [raw,lt_add_iff_pos_right,excess]
  have a : 5 ≤ (n:ℝ) := by exact_mod_cast d
  exact div_pos (mul_pos (positive (by omega)) (sq_pos_of_pos (by linarith))) (by linarith)

def fourTilt : Directions := fun k =>
  if k then ⟨4/5,3/5,by norm_num⟩ else ⟨24/25,-7/25,by norm_num⟩

theorem four : 2 < predicted 4 fourTilt 1 := by
  norm_num [predicted,singletonRate,volume,Circle.multiplicity,gain,paired,fourTilt,Nat.choose]

theorem six (b : ℝ) :
    predicted 6 (simple 6 (by decide)) b = 2 + 5/384*(7*b-5) := by
  rw [noisy_value]
  norm_num [cosine,singletonRate,volume,Circle.multiplicity,Nat.choose]
  ring

end

variable [NeZero q] (i : ZMod n) (u : Wave n q) (e : (n : ZMod q) ≠ 0)
variable (g : Wall.energy (fixed (graph n)) u = 0) (w : weight u = 1)
include e g w

theorem violation (d : 4 ≤ n) :
    ∃ v, 2 < Bell.score (protocol i v) u := by
  rcases d.eq_or_lt with a|a
  · subst n
    exact ⟨fourTilt,by rw [exact_score fourTilt i u e g w]; exact four⟩
  exact ⟨simple n (by omega),by rw [exact_score _ i u e g w]; exact five_up a⟩

end ClockNetwork.EdgeBell
