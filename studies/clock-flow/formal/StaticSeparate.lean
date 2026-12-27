import ClockFlow.StaticRegion
import ClockFlow.StaticHelly

/-! One weighted yes/no score separates the whole static model from a data box. Compactness handles infinitely many different available tests. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module
variable {T E D : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] [T2Space D] [FiniteDimensional ℝ D]
  {W : Set E} {F : T → E →L[ℝ] ℝ} {p δ : T → ℝ} {A : Set T} {s : Finset T}

theorem separate [Fintype T] (m : Model W) (d : ∀ t, 0≤δ t) :
    ¬fits W F p δ Set.univ ↔ witness W F p δ := by
  refine ⟨?_,sound⟩
  intro n
  obtain ⟨k,g⟩ := predicted m F
  obtain ⟨f,u,v,a,h,b⟩ := geometric_hahn_banach_compact_closed g k
    (convex_Icc _ _) isClosed_Icc (disjoint n)
  obtain ⟨c,r⟩ := coordinates f
  apply normalize c m.populated
  intro x w
  have y := (lt_trans ((a _ ⟨x,w,rfl⟩).trans h) (b _ (inside d p c)))
  rw [at_endpoint,← r,← r]
  exact sub_pos.mpr y

def evidence (W : Set E) (F : T → E →L[ℝ] ℝ) (p δ : T → ℝ) (s : Finset T) :=
  witness W (fun i : s => F i) (fun i => p i) (fun i => δ i)

theorem reduce (m : Model W) (d : ∀ t, 0≤δ t) :
    ¬fits W F p δ (s : Set T) ↔ evidence W F p δ s := by
  rw [evidence,← separate m (fun t : s => d t)]
  apply not_congr
  constructor
  · rintro ⟨x,a,h⟩
    exact ⟨x,a,fun i _ => h i i.property⟩
  rintro ⟨x,a,h⟩
  exact ⟨x,a,fun i y => h ⟨i,y⟩ (Set.mem_univ _)⟩

theorem alternative (m : Model W) (d : ∀ t, 0≤δ t) (c : E →L[ℝ] D)
    (inj : Set.InjOn c W) :
    ¬fits W F p δ Set.univ ↔
    ∃ s : Finset T, s.card≤finrank ℝ D + 1 ∧ evidence W F p δ s := by
  rw [global m c inj]
  push_neg
  exact exists_congr fun _ => and_congr_right fun _ => reduce m d

end ClockFlow.StaticTest
