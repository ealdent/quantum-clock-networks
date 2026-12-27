import ClockFlow.StaticSeparate

/-! A signed witness can be read as a randomized binary question. Reversing the reported bit handles a negative coefficient. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module
variable {T E D : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] [T2Space D] [FiniteDimensional ℝ D]
  {W : Set E} {F : T → E →L[ℝ] ℝ} {p δ : T → ℝ} {A : Set T} {s : Finset T}
variable [Fintype T]

def answer (c : ℝ) (y : ℝ) := if 0≤c then y else 1-y

def score (c p : T → ℝ) := ∑ t, |c t| * answer (c t) (p t)

def radius (c δ : T → ℝ) := ∑ t, |c t| * δ t

theorem contribution (a x y : ℝ) : |a| * answer a x-|a| * answer a y=a*(x-y) := by
  by_cases h : 0≤a
  · rw [abs_of_nonneg h,answer,answer,if_pos h,if_pos h,mul_sub]
  rw [abs_of_neg (not_le.mp h),answer,answer,if_neg h,if_neg h]
  ring

theorem gap (c p δ y : T → ℝ) : score c p-score c y-radius c δ=margin p δ c y := by
  simp only [score,radius,margin,← sum_sub_distrib,contribution]

theorem operational (m : Model W) (d : ∀ t, 0≤δ t) :
    ¬fits W F p δ Set.univ ↔
    ∃ c : T → ℝ, ∑ t, |c t|=1 ∧
      ∀ x ∈ W, score c (fun t => F t x)+radius c δ<score c p := by
  rw [separate m d]
  unfold witness
  refine exists_congr fun c => and_congr_right fun _ => forall_congr' fun x =>
    forall_congr' fun _ => ?_
  rw [← gap]
  constructor <;> intro h <;> linarith

theorem safe {c : T → ℝ} (u : ∑ t, |c t|=1) (h : ∀ t, p t ∈ Set.Icc (0:ℝ) 1) :
    score c p ∈ Set.Icc (0:ℝ) 1 := by
  have i : ∀ t, answer (c t) (p t) ∈ Set.Icc (0:ℝ) 1 := by
    intro t
    rw [answer]
    split
    · exact h t
    exact ⟨sub_nonneg.mpr (h t).2,sub_le_self _ (h t).1⟩
  constructor
  · exact sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (i t).1
  exact (sum_le_sum fun t _ => mul_le_of_le_one_right (abs_nonneg _) (i t).2).trans_eq u

end ClockFlow.StaticTest
