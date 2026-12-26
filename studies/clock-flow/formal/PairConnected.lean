import ClockFlow.PairCut

/-! Connectivity is also necessary for full control by pairs.
The criterion is symmetric because the physical contacts are. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Rungs Cells
variable {n : ℕ} {E : Links n}

theorem connected_iff (many : 2≤n) (symm : ∀ i j, E i j → E j i) :
    Connected E ↔ ∀ U, Reversible U → Fixed U (emptyWord n) → Joint E U := by
  constructor
  · exact fun c U r w => (universal c many U).mpr ⟨r,w⟩
  intro q i j
  by_contra h
  let d := fun k => Relation.ReflTransGen E i k
  have c (a b : Fin n) (v : E a b) : d a ↔ d b :=
    ⟨fun p => p.tail v,fun p => p.tail (symm a b v)⟩
  apply missing_pair (d := d) (i := i) c Relation.ReflTransGen.refl h
  let e := Equiv.swap (lone i) (lone j)
  have a (k : Fin n) : emptyWord n ≠ lone k := by
    intro w; have g := congrFun w k; simp [emptyWord,lone] at g
  have m : e (emptyWord n) = emptyWord n := Equiv.swap_apply_of_ne_of_ne (a _) (a _)
  apply q _ (pull_rev (e := e) (fun s => by simp [e]))
  intro s
  have u : e s=emptyWord n ↔ s=emptyWord n := by
    conv_lhs => rhs; rw [← m]
    exact e.injective.eq_iff
  simp [pull,u]

end ClockFlow.TwoSite
