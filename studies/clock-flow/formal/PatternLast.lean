import ClockFlow.PatternHide

/-! The last position is completely determined when the order
must be a permutation. Every ordering of the preceding positions works. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}
variable {n : ℕ} {π ρ : J ≃ Fin n}
variable {R : Finset (Rule J)}

theorem last_scan (π : J ≃ Fin n) (h : 0<n) (i : J) :
    (scan π h).valid (satisfies (lastRules i)) ↔ (π i).val+1=n := by
  constructor
  · intro c
    let j := π.symm ⟨n-1,by omega⟩
    have v : (π j).val=n-1 := by simp [j]
    by_cases d : j=i
    · rw [← d,v]; omega
    have m : missing j ⊆ initial π (n-1) := by
      intro r t
      have q : (π r).val≠(π j).val :=
        fun e => (mem_erase.mp t).1 (π.injective (Fin.ext e))
      rw [mem_initial]
      omega
    have b := (last_requirement _ _).mp (c (n-1) (by omega)) j d m
    have a := (mem_initial _ _ _).mp b
    omega
  intro e k _
  apply (last_requirement _ _).mpr
  intro j d s
  have t := s (show i ∈ missing j from mem_erase.mpr ⟨Ne.symm d,mem_univ _⟩)
  have b := (mem_initial π k i).mp t
  exact (mem_initial π k j).mpr (by omega)

theorem forced_last [Nonempty I] (i : J) {e : ℝ} (z : 0<e)
    (t : ∀ j, (E j).IsHermitian) :
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ (∀ x y, |size J * w x y-1|<e) ∧
      (∀ A : Finset J, A.card+1<Fintype.card J → ∀ x,
        group (hide false A) (w x)=group (hide false A) (fun _ => 1/size J)) ∧
      ∀ n, ∀ π : J ≃ Fin n, ∀ h : 0<n,
        feasible ((scan π h).plan false false) E (idle I w) ↔ (π i).val+1=n := by
  obtain ⟨a,k,u,l⟩ := small (lastRules i).card z
  have b : balanced (law (lastRules i) a) :=
    ⟨law_pos k u,law_row (proper_last i) _,law_column _ _⟩
  refine ⟨_,b,law_close k l,fun A m x => hidden i m _ x,?_⟩
  have r : autonomous false false (effects (idle I (law (lastRules i) a))) =
      satisfies (lastRules i) :=
    funext fun A => propext ((idle_iff b A).trans (law_exact k A))
  intro n π h
  rw [chain_test _ _ _ (idle_full _ b) t (idle_conserves _ E),r,last_scan]

end ClockFlow.Schedule
