import ClockFlow.Regular

/-! Finite attainment. The best competing orientation is selected over
all sign tables with a triangle, allowing every possible vector response. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ}

theorem finite_signs : {T : Matrix P P ℝ | Census.Signs T}.Finite := by
  have ranges : ({f : P → ℝ | ∀ i, f i ∈ ({0,1,-1} : Set ℝ)}).Finite :=
    Set.Finite.pi' fun _ => by simp
  have boxes : ({f : P → P → ℝ | ∀ i, ∀ j, f i j ∈ ({0,1,-1} : Set ℝ)}).Finite :=
    Set.Finite.pi' (t := fun _ => {g : P → ℝ | ∀ j, g j ∈ ({0,1,-1} : Set ℝ)})
      fun _ => ranges
  refine boxes.subset fun T (h : Census.Signs T) i j => ?_
  by_cases ij : i = j
  · simp [ij,h.diag]
  rcases h.values i j ij with a | a <;> simp [a]

theorem worst_rival (h : Safe r) (s : Census.Signs S) (cyc : Cyclic S) :
    ∃ T x, Census.Signs T ∧ Cyclic T ∧ Responds r T x ∧ Rival r T x := by
  classical
  let candidates := {T : Matrix P P ℝ | Census.Signs T ∧ Cyclic T}
  have f : candidates.Finite := finite_signs.subset fun _ p => p.1
  have ne : f.toFinset.Nonempty := ⟨S,f.mem_toFinset.mpr ⟨s,cyc⟩⟩
  let best (T : Matrix P P ℝ) := if t : Census.Signs T then
    (solvable h t).exists.choose else 0
  have sol (T) (t : Census.Signs T) : Responds r T (best T) := by
    unfold best
    rw [dif_pos t]
    exact (solvable h t).exists.choose_spec
  obtain ⟨T,atT,le⟩ := f.toFinset.exists_max_image (fun T => reading r (best T)) ne
  obtain ⟨t,c⟩ := f.mem_toFinset.mp atT
  refine ⟨T,best T,t,c,sol T t,?_⟩
  intro U u d y
  rw [observed (sol T t)]
  exact (best_vector h u (sol U u) y).trans (le U (f.mem_toFinset.mpr ⟨u,d⟩))

theorem rival_dominates (h : Safe r) (s : Census.Signs S) (cyc : Cyclic S)
    {x} (v : Responds r S x) :
    ∃ T y, Census.Signs T ∧ Cyclic T ∧ Responds r T y ∧
      Rival r T y ∧ reading r x ≤ reading r y := by
  obtain ⟨T,y,t,c,w,d⟩ := worst_rival h s cyc
  refine ⟨T,y,t,c,w,d,?_⟩
  simpa only [observed v,observed w] using d S s cyc x

end ClockFlow.Envelope
