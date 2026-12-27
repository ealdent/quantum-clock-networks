import ClockFlow.PatternStationary

/-! An arbitrarily weak static record law with any prescribed
family of admissible cuts, on top of any given stationary system. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}

theorem frozen_cost {R H : Operator I} (r : Commute H R)
    (w : Bits J → Bits J → ℝ) (e : Bits J × Bits J → ℝ) :
    Commute (blockDiagonal fun z => H + (e z) • (1:Operator I)) (frozen R w) := by
  apply menu_commute
  intro z
  exact (r.add_left ((Commute.one_left _).smul_left (e z))).smul_right _

theorem joint_seen (R F : Operator I) (b : balanced w) (x y : Bits J) :
    (trace (frozen R w * (flag I (x,y) * blockDiagonal (fun _ => F)))).re =
      (trace (channel (idle I w x y) R * F)).re / size J := by
  rw [frozen,joint_read,pairWeight,idle_channel b,Matrix.smul_mul,trace_smul,Complex.smul_re,
    smul_eq_mul]
  ring

theorem universality [Nonempty I] {R : Operator I} (c : Family C) {e : ℝ} (h : 0<e)
    (t : ∀ i, (E i).IsHermitian) (r : GroundRelation.density R)
    (u : ∀ i, Commute (E i) R) :
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ (∀ x y, |size J * w x y-1|<e) ∧
      GroundRelation.density (frozen R w) ∧
      (∀ i, Commute (blockDiagonal (fun _ : Bits J × Bits J => E i)) (frozen R w)) ∧
      (∀ x y, channel (idle I w x y) R=w x y • R) ∧
      (∀ n, ∀ d : Chain J n, feasible (d.plan false false) E (idle I w) ↔ d.valid C) ∧
      ∀ m, realizesWithin (idle I w) false false E m ↔ removes C m := by
  obtain ⟨f,b,v,d,k⟩ := idle_schedules c h t
  exact ⟨f,b,v,frozen_valid r b,fun i => frozen_commutes (u i) f,
    fun x y => idle_channel b x y R,d,k⟩

end ClockFlow.Schedule
