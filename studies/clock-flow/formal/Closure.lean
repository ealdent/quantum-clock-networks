import ClockFlow.LoopError

/-! No unilateral change on a closed unitary circuit at fixed input.
A second change elsewhere can compensate the first. -/
noncomputable section
namespace ClockFlow
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {u v : G} {P A B R : G ≃ₗᵢ[ℂ] G} {a b : ℝ}

theorem closure_obstruction (h : R (A (P u)) = u) (k : R (B (P u)) = u) :
    A (P u) = B (P u) :=
  R.injective (h.trans k.symm)

theorem closure_cost (h : dist (R (A (P u))) u ≤ a) (k : dist (R (B (P v))) v ≤ b) :
    dist (A (P u)) (B (P v)) ≤ a + dist u v + b ∧
    dist (A (P u)) (B (P u)) ≤ a + 2*dist u v + b := by
  have h1 := dist_triangle (R (A (P u))) u v
  have h2 := dist_triangle (R (A (P u))) v (R (B (P v)))
  rw [R.isometry.dist_eq,dist_comm v] at h2
  have h3 := dist_triangle (A (P u)) (B (P v)) (B (P u))
  rw [B.isometry.dist_eq,P.isometry.dist_eq,dist_comm v u] at h3
  constructor <;> linarith

omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] in
theorem changed_contact {α : Type*} [AddCommGroup α] [Module ℂ α]
    {x y w z : α} {d c : ℂ} (nc : c ≠ 0)
    (front : x + d • w - c • w = y + d • z - c • z)
    (back : x + d • w + c • w = y + d • z + c • z) : x = y ∧ w = z := by
  have e : (2*c) • (w-z) = 0 := by
    calc
      _ = (x + d • w + c • w - (x + d • w - c • w)) -
          (y + d • z + c • z - (y + d • z - c • z)) := by module
      _ = 0 := by rw [front,back,sub_self]
  have t := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero nc))
  rw [t] at back
  exact ⟨add_right_cancel (add_right_cancel back),t⟩

end ClockFlow
