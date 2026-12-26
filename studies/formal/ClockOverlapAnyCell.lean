import Formal.ClockOverlapLayer

/-! A single fixed cell can answer on every supported word. No
postselection, origin, initial pointer value or series of visits. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident
open Resident.Ring (Mask)
variable {n : ℕ} [NeZero n] {q : Mask n} {μ κ : ℝ} (h : 2 ≤ n)

def display (b : Bool) (f : State n) : Joint n :=
  fun z => if z = blank b then f else 0

omit [NeZero n] in
theorem empty_chip (q : Mask n) (μ : ℝ) (z : Mask n) :
    level h q μ 0 + surcharge z 0 = 0 := by
  have a (i : Fin n) : disagree i (z i) (0 : State n) = 0 := by
    funext x
    simp [disagree,sense]
  simp [level,Law.inner,surcharge,probe,a,Law.mass]

omit [NeZero n] in
theorem single_chip (q : Mask n) (μ : ℝ) (b : Bool) (f : State n) :
    weight (display b f) = Law.mass f ∧
    total h q μ (display b f) = level h q μ f + probe (blank b) f := by
  constructor
  · rw [weight,sum_eq_single (blank b)]
    · simp [display]
    · intro z _ k; simp [display,k,Law.mass]
    · simp
  · rw [total,sum_eq_single (blank b)]
    · simp [display,surcharge]
    · intro z _ k
      rw [display,if_neg k,empty_chip]
    · simp

theorem attained_total (k : Setting q μ κ) :
    ∃ F, 0 < weight F ∧ total h q μ F = baseCost q μ * weight F := by
  obtain ⟨f,p,t⟩ := exists_floor h q μ
  let b := obstructed (test q)
  obtain ⟨m,e⟩ := single_chip h q μ b f
  have a := (at_floor h k t).1
  have d : loss q f = 0 := by
    have w := excess h k f
    rw [t] at w
    by_contra ne
    have := mul_pos (positive_margin k) (lt_of_le_of_ne (loss_nn q f) (Ne.symm ne))
    linarith
  have ok : probe (blank b) f = 0 := by
    rw [loss,a,(Law.zero_mass _).mpr rfl,add_zero,wrong] at d
    rw [probe_clean b f a]
    unfold b
    cases u : obstructed (test q) <;> simpa [u] using d
  refine ⟨display b f,?_⟩
  rw [m,e,ok,add_zero,t]
  exact ⟨p,rfl⟩

theorem wrong_nn (q : Mask n) (F : Joint n) (i : Fin n) : 0 ≤ wrong_at q F i := by
  refine sum_nonneg fun _ _ => ?_
  split <;> first | exact le_rfl | exact Law.positive_mass _

theorem total_least (k : Setting q μ κ) (F : Joint n) :
    baseCost q μ * weight F ≤ total h q μ F :=
  (le_add_of_nonneg_right (mul_nonneg (positive_margin k).le (wrong_nn q F 0))).trans
    (local_bound h k F 0)

theorem at_every_cell (k : Setting q μ κ) {F : Joint n}
    (low : total h q μ F = baseCost q μ * weight F) (i : Fin n) :
    wrong_at q F i = 0 := by
  by_contra e
  have := mul_pos (positive_margin k) (lt_of_le_of_ne (wrong_nn q F i) (Ne.symm e))
  linarith only [this,low,local_bound h k F i]

theorem reports (k : Setting q μ κ) {F : Joint n}
    (low : total h q μ F = baseCost q μ * weight F)
    {z : Mask n} {x : Raw n} (seen : F z x ≠ 0) (i : Fin n) :
    z i = false ↔ ∃ r, Section Resident.Ring.Panel.shift (test q) r := by
  have answer : z i = obstructed (test q) := by
    have y := at_every_cell h k low i
    rw [wrong_at,sum_eq_zero_iff_of_nonneg (by
      intro _ _; split <;> first | exact le_rfl | exact Law.positive_mass _)] at y
    by_contra t
    have yh := y z (mem_univ _)
    rw [if_neg t,Law.zero_mass] at yh
    exact seen (congrFun yh x)
  rw [answer,classification h,← twice q]
  rcases alternatives (test q) with e|e
  · simp [no e,e]
  · rw [yes e,e]; norm_num

end ClockNetwork.Overlap.Book
