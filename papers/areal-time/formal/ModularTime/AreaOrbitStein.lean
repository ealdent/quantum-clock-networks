import ModularTime.AreaOrbitPrior

/-! The second-order Stein identity from the coordinate adjoint rule.
A is an algebra of test functions closed under the commuting partial
derivatives. The rule itself is the Gaussian integration by parts
input and is not proved here. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Finset
set_option maxHeartbeats 1100000
variable {I A : Type*} [Fintype I] [CommRing A]
  {D : I → A →+ A} {p : I → A} {E : A →+ ℝ}

def stein (D : I → A →+ A) (p V : I → A) : A :=
  ∑ i, (p i*V i - D i (V i))

theorem stein_second
    (prod : ∀ i x y, D i (x*y) = D i x*y+x*D i y)
    (comm : ∀ i j x, D i (D j x) = D j (D i x))
    (adj : ∀ i x y, E ((p i*x-D i x)*y) = E (x*D i y))
    (V : I → A) :
    E ((stein D p V)^2) =
    (∑ i, ∑ j, E (V i*D i (p j)*V j)) +
      ∑ i, ∑ j, E (D i (V j)*D j (V i)) := by
  have step (i j : I) :
      E ((p i*V i-D i (V i))*(p j*V j-D j (V j))) =
        E (V i*D i (p j)*V j) + E (D i (V j)*D j (V i)) := by
    rw [adj,map_sub,prod,comm i j]
    rw [show V i * (D i (p j) * V j + p j * D i (V j) - D j (D i (V j))) =
      V i*D i (p j)*V j + (p j*D i (V j)-D j (D i (V j)))*V i by ring]
    rw [map_add,adj]
  unfold stein
  rw [sq,sum_mul,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => step i j

theorem trace_square_upper (D : I → I → ℝ) :
    (∑ i, ∑ j, D i j * D j i) ≤ ∑ i, ∑ j, (D i j)^2 := by
  have h : (∑ i, ∑ j, 2*(D i j * D j i)) ≤
      ∑ i, ∑ j, ((D i j)^2 + (D j i)^2) := by
    apply sum_le_sum
    intro i _
    exact sum_le_sum fun j _ => by linarith only [sq_nonneg (D i j-D j i)]
  simp_rw [← mul_sum,sum_add_distrib] at h
  rw [sum_comm (f:=fun i j => (D j i)^2)] at h
  linarith only [h]

end ModularTime.Gowdy.Typical
