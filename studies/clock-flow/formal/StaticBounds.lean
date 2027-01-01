import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Observation bands for an arbitrary, possibly infinite, collection of fixed probability tests. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module
variable {T E D : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] [T2Space D] [FiniteDimensional ℝ D]
  {W : Set E} {F : T → E →L[ℝ] ℝ} {p δ : T → ℝ} {A : Set T} {s : Finset T}

structure Model (W : Set E) : Prop where
  populated : W.Nonempty
  compact : IsCompact W
  convex : Convex ℝ W

def fits (W : Set E) (F : T → E →L[ℝ] ℝ) (p δ : T → ℝ) (A : Set T) :=
  ∃ x ∈ W, ∀ t ∈ A, |p t-F t x|≤δ t

def band (W : Set E) (F : T → E →L[ℝ] ℝ) (p δ : T → ℝ) (t : T) :=
  W ∩ {x | |p t-F t x|≤δ t}

theorem bounded (m : Model W) (F : T → E →L[ℝ] ℝ) (p δ : T → ℝ) (t : T) :
    IsCompact (band W F p δ t) :=
  m.compact.inter_right (isClosed_le (continuous_const.sub (F t).continuous).abs continuous_const)

theorem shape (m : Model W) (F : T → E →L[ℝ] ℝ) (p δ : T → ℝ) (t : T) :
    Convex ℝ (band W F p δ t) := by
  refine m.convex.inter ?_
  intro x hx y hy a b ha hb h
  change |p t-F t x|≤δ t at hx
  change |p t-F t y|≤δ t at hy
  change |p t-F t (a • x + b • y)|≤δ t
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    show p t-(a*F t x+b*F t y)=a*(p t-F t x)+b*(p t-F t y) by
      linear_combination -p t*h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,h,one_mul])

theorem restrict (h : fits W F p δ A) {B : Set T} (b : B ⊆ A) : fits W F p δ B := by
  obtain ⟨x,w,g⟩ := h
  exact ⟨x,w,fun t y => g t (b y)⟩

end ClockFlow.StaticTest
