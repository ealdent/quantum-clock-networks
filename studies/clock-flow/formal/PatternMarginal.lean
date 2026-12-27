import ClockFlow.PatternTable

/-! The visible marginal splits by requirement. Terms involving a
hidden output vanish. The other terms depend only on the visible settings. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ} {R : Finset (Rule J)}

def contrast (A : Finset J) (z : Bits J) (r : Rule J) :=
  group (hide false A) (character r.1) z

theorem project_signal (R : Finset (Rule J)) (A : Finset J) (z x : Bits J) :
    group (hide false A) (signal R x) z =
      ∑ r ∈ R, value (x r.2) * contrast A z r := by
  unfold group signal
  have t (y : Bits J) :
      (if hide false A y=z then ∑ r ∈ R, value (x r.2)*character r.1 y else 0) =
      ∑ r ∈ R, value (x r.2)*(if hide false A y=z then character r.1 y else 0) := by
    by_cases h : hide false A y=z <;> simp [h]
  simp_rw [t]
  rw [sum_comm]
  simp only [contrast,group,mul_sum]

theorem project_law (R : Finset (Rule J)) (A : Finset J) (z x : Bits J) (a : ℝ) :
    group (hide false A) (law R a x) z =
      (group (hide false A) (fun _ => (1:ℝ)) z +
       a*group (hide false A) (signal R x) z)/size J := by
  unfold group
  rw [mul_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun y _ => by
    by_cases h : hide false A y=z <;> simp [h,law]

theorem law_allowed (m : satisfies R A) (a : ℝ) : autonomous false false (law R a) A := by
  intro x
  funext z
  rw [project_law,project_law,project_signal,project_signal]
  congr 3
  apply sum_congr rfl
  intro r t
  by_cases k : r.1 ⊆ A
  · rw [hide,if_pos (m _ t k)]
  rw [contrast,char_hidden k,mul_zero,mul_zero]

end ClockFlow.Schedule
