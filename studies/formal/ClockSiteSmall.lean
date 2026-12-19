import Formal.ClockSiteThreshold

/-!
Exact cutoffs for the triangle, four and six. These are about
exceeding +2 with the specified response on each local symbol.
They make no claim that other measurements would be optimal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

open scoped Real

theorem three (b : ℝ) (h : 0 ≤ b) (l : b ≤ 1) (v : Directions) :
    predicted 3 v b ≤ 2 := by
  by_contra! d
  have w := necessary (by decide : 2 < 3) h v d
  norm_num [discriminant,K,R] at w
  nlinarith

theorem four_cutoff (b : ℝ) (h : 0 ≤ b) (l : b ≤ 1) :
    (∃ v, 2 < predicted 4 v b) ↔ (√46-2)/6 < b := by
  rw [cutoff (by decide : 2 < 4) h l]
  have d : (√46-2)/6 < b ↔ √46 < 6*b+2 := by constructor <;> intro k <;> linarith
  rw [d,← sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith),Real.sq_sqrt (by norm_num)]
  norm_num [discriminant,K,R]
  constructor <;> intro k <;> nlinarith

theorem six_cutoff (b : ℝ) (h : 0 ≤ b) (l : b ≤ 1) :
    (∃ v, 2 < predicted 6 v b) ↔ (√73-5)/8 < b := by
  rw [cutoff (by decide : 2 < 6) h l]
  have d : (√73-5)/8 < b ↔ √73 < 8*b+5 := by constructor <;> intro k <;> linarith
  rw [d,← sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith),Real.sq_sqrt (by norm_num)]
  norm_num [discriminant,K,R]
  constructor <;> intro k <;> nlinarith

theorem simple_cutoff (b : ℝ) :
    2 < predicted 6 (simple 6 (by decide)) b ↔ 5/7 < b := by
  rw [six]
  constructor <;> intro k <;> linarith

theorem size_iff {n : ℕ} (a : 2 < n) :
    (∃ v, 2 < predicted n v 1) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨v,k⟩
    by_contra d
    have f : n = 3 := by omega
    subst n; exact (three 1 zero_le_one le_rfl v).not_gt k
  intro k
  rcases k.eq_or_lt with e|e
  · subst n; exact ⟨_,four⟩
  exact ⟨_,five_up e⟩

variable {q : ℕ} [NeZero q] [Fact (2 < 6)] (i : ZMod 6) (u : Wave 6 q)
variable (e : (6 : ZMod q) ≠ 0) (g : Wall.energy (fixed (graph 6)) u = 0) (s : weight u = 1)
include e g s

theorem six_local :
    Bell.score (protocol i (simple 6 (by decide))) u = 2 + 5/192 ∧
    copied i (simple 6 (by decide)) u = 2 - 25/384 := by
  have e' : ((6:ℕ) : ZMod q) ≠ 0 := by simpa
  constructor
  · rw [exact_score _ i u e' g s,six]
    norm_num
  have d := exact_noise (simple 6 (by decide)) 0 i u e' g s
  rw [six,noisy,zero_mul,zero_add,sub_zero,one_mul] at d
  rw [d]
  norm_num

end ClockNetwork.EdgeBell
