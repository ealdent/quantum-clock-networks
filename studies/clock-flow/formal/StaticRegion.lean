import ClockFlow.StaticMargin

/-! The prediction set is compact and convex. A tolerance band is a closed box. Its least signed score has a coordinate formula. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module
variable {T E D : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] [T2Space D] [FiniteDimensional ℝ D]
  {W : Set E} {F : T → E →L[ℝ] ℝ} {p δ : T → ℝ} {A : Set T} {s : Finset T}
variable [Fintype T]

def predictions (W : Set E) (F : T → E →L[ℝ] ℝ) :=
  (fun x t => F t x) '' W

def box (p δ : T → ℝ) := Set.Icc (p-δ) (p+δ)

def endpoint (p δ c : T → ℝ) (t : T) := if 0≤c t then p t-δ t else p t+δ t

omit [Fintype T] in
theorem inside (h : ∀ t, 0≤δ t) (p c : T → ℝ) : endpoint p δ c ∈ box p δ := by
  constructor <;> intro t <;> rw [endpoint] <;> simp only [Pi.add_apply,Pi.sub_apply] <;>
    split <;> linarith [h t]

theorem at_endpoint (p δ c y : T → ℝ) :
    margin p δ c y=(∑ t, c t*endpoint p δ c t)-∑ t, c t*y t := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [endpoint]
  split
  · rename_i h
    rw [abs_of_nonneg h]
    ring
  rename_i h
  rw [abs_of_neg (not_le.mp h)]
  ring

omit [Fintype T] in
theorem predicted (m : Model W) (F : T → E →L[ℝ] ℝ) :
    IsCompact (predictions W F) ∧ Convex ℝ (predictions W F) := by
  refine ⟨m.compact.image (continuous_pi fun t => (F t).continuous),?_⟩
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ u v i j k
  refine ⟨_,m.convex a b i j k,?_⟩
  ext t
  simp

omit [Fintype T] in
theorem disjoint (h : ¬fits W F p δ Set.univ) :
    Disjoint (predictions W F) (box p δ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,a,rfl⟩ b
  apply h
  refine ⟨x,a,?_⟩
  intro t _
  have i := b.1 t
  have j := b.2 t
  change p t-δ t≤F t x at i
  change F t x≤p t+δ t at j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ClockFlow.StaticTest
