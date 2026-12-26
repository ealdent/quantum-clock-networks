import Formal.ClockOverlapPadRefinement

/-! No accepted report forces learning, even if an occupation
of some distinct permitted neighbour is granted. A single choice
of neighbour works for all questions about the lamp data. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
variable {n : ℕ} [NeZero n] {r s : Row n} {z w : Board n}

omit [NeZero n] in
theorem reverse_banks (p : apart (board r) (board s)) :
    apart (board r.swap) (board s.swap) := by
  obtain ⟨i,j,e,a,b⟩ := p
  exact ⟨j,i,e.symm,b,a⟩

omit [NeZero n] in
theorem swap_mask (r : Row n) : unionMask (board r.swap) = unionMask (board r) := by
  funext i
  exact Bool.or_comm _ _

theorem richer_board (h : 2 ≤ n) (p : Compact r) :
    ∃ s, Compact s ∧ apart (board r) (board s) ∧ sufficient (board s) (board r) := by
  obtain ⟨x,b,i,d,e⟩ := form h p
  obtain ⟨s,q,k,f⟩ := alternative h d b i.isLt
  rcases e with t|t
  · rw [t]
    exact ⟨s,q,k,f⟩
  · have l : r = (line x b i.val).swap := congrArg Prod.swap t
    rw [l]
    refine ⟨s.swap,exchange h q,reverse_banks k,?_⟩
    simpa only [sufficient,swap_mask] using
      (show sufficient (board s) (board (line x b i.val)) from f)

def answers {X : Type} (z : Board n) (v : World (Fin n)) (Q : World (Fin n) → X) :=
  ∀ u, view (unionMask z) u = view (unionMask z) v → Q u = Q v

omit [NeZero n] in
theorem at_least (p : sufficient w z) {X : Type} (v : World (Fin n)) (Q : World (Fin n) → X)
    (t : answers z v Q) : answers w v Q :=
  fun u e => t u (p _ _ e)

omit [NeZero n] in
theorem no_lamp (p : sufficient w z) (i : Fin n) : ¬acquired w z i :=
  fun t => t.2.1 (fun v e => t.2.2 v (p _ _ e))

/-- The same witness handles every question and every lamp. Even
the private inputs agree. Their equality is a conclusion here. -/
theorem universal (h : 2 ≤ n) (t : accepts z) :
    ∃ w, accepts w ∧ apart z w ∧
      Ring.world z.1.2.1 = Ring.world w.1.2.1 ∧ sufficient w z ∧
      (∀ {X : Type} (v : World (Fin n)) (Q : World (Fin n) → X), answers z v Q → answers w v Q) ∧
      ∀ i, ¬acquired w z i := by
  obtain ⟨r,p,rfl⟩ := (support h z).mp t
  obtain ⟨s,q,d,f⟩ := richer_board h p
  exact ⟨board s,(support h _).mpr ⟨_,q,rfl⟩,d,(preserve h p q d).1,
    f,fun v Q => at_least f v Q,no_lamp f⟩

theorem sole_neighbour (h : 2 ≤ n) (t : accepts z)
    (only : ∀ v, accepts v → apart z v → v = w) : sufficient w z ∧ ∀ i, ¬acquired w z i := by
  obtain ⟨v,a,b,_,c,_,d⟩ := universal h t
  exact only v a b ▸ (show sufficient v z ∧ ∀ i, ¬acquired v z i from ⟨c,d⟩)

end ClockNetwork.Overlap.Pad
