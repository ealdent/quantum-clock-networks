import ClockFlow.PatternScalar

/-! The scalar construction has exactly the same tests in every
nonempty data dimension, with the same admissible chains of cuts. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}

theorem idle_group (b : balanced w) (A : Finset J) (x y : Bits J) :
    group (hide false A) (effects (idle I w) x) y=
    group (hide false A) (w x) y • (1:Operator I) := by
  rw [group,group,sum_smul]
  apply sum_congr rfl
  intro v _
  rw [idle_word b]
  split <;> simp

theorem idle_iff [Nonempty I] (b : balanced w) (A : Finset J) :
    autonomous false false (effects (idle I w)) A ↔ autonomous false false w A := by
  constructor
  · intro h x
    funext y
    have t := congrFun (h x) y
    rw [idle_group b,idle_group b] at t
    exact (smul_left_injective ℝ (one_ne_zero : (1:Operator I)≠0)) t
  intro h x
  funext y
  rw [idle_group b,idle_group b,h x]

theorem idle_family (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (c : Family C) {e : ℝ} (h : 0<e) :
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ (∀ x y, |size J * w x y-1|<e) ∧
      completeAt (idle I w) ∧ autonomous false false (effects (idle I w))=C := by
  obtain ⟨f,b,u,m⟩ := realization c h
  exact ⟨f,b,u,idle_full _ b,funext fun A => propext ((idle_iff b A).trans (m A))⟩

theorem idle_schedules [Nonempty I] (c : Family C) {e : ℝ} (h : 0<e)
    (t : ∀ i, (E i).IsHermitian) :
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ (∀ x y, |size J * w x y-1|<e) ∧
      (∀ n, ∀ d : Chain J n, feasible (d.plan false false) E (idle I w) ↔ d.valid C) ∧
      ∀ m, realizesWithin (idle I w) false false E m ↔ removes C m := by
  obtain ⟨f,b,u,k,m⟩ := idle_family I c h
  refine ⟨f,b,u,fun n d => ?_,fun r => ?_⟩
  · rw [chain_test d false false k t (idle_conserves f E),m]
  rw [budget_test k t (idle_conserves f E),m]

end ClockFlow.Schedule
