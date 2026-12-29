import ADMDeterminant
import ADMMomentum

/-! # Checking the connection tangent against the Christoffel formula

The covariant construction used by the bracket agrees with directly
differentiating the coordinate formula. This includes the variation
of the inverse metric in the raised index of the Christoffel symbol.
-/
noncomputable section
namespace ADM.Metric
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R} (g : Metric C)

theorem lower_deriv (T : Tensor R) (k : I) :
    dT C k (both g.q T) =
      act (transpose (slice g.G k)) (both g.q T) + act (both g.q T) (slice g.G k) +
      both g.q (g.cov T k) := by
  simp only [both_act, sym_transpose g.sq, dT_act, g.dq, cov, add_act, act_add, act_assoc]
  abel

theorem lower_connection {T : Tensor R} (ht : Sym T) (k : I) :
    both g.q (g.cov T k) =
      act g.q (slice (g.change T) k) + act (transpose (slice (g.change T) k)) g.q := by
  rw [← g.change_metric ht, both_add, both_act, both_act, sym_transpose g.sq, act_assoc,
    g.inverse, act_delta, act_assoc g.b, ← act_assoc g.q g.b, g.reverse, delta_act]

theorem linearized_compatibility {T : Tensor R} (ht : Sym T) (k i j : I) :
    let h := both g.q T
    let X := g.change T
    C.d k (h i j) = ∑ a, (g.G a k i * h a j + g.G a k j * h i a +
      X a k i * g.q a j + X a k j * g.q i a) := by
  have e := congrFun (congrFun (g.lower_deriv T k) i) j
  rw [g.lower_connection ht] at e
  simp only [dT, Pi.add_apply, act, slice, transpose, ← sum_add_distrib] at e
  dsimp only
  rw [e]
  exact sum_congr rfl fun _ _ => by ring

theorem lower_first (k i j : I) :
    firstKind C g.q k i j = ∑ l, g.q k l * g.G l i j := by
  unfold firstKind
  rw [g.sq k j, g.sq k i, ← g.christoffel, ← mul_assoc, mul_comm _ (2:R), two_half, one_mul]
  exact sum_congr rfl fun l _ => by rw [g.sq k l, mul_comm]

theorem lower_first_change {T : Tensor R} (ht : Sym T) (k i j : I) :
    let h := both g.q T
    firstKind C h k i j = ∑ l, (h k l * g.G l i j + g.q k l * g.change T l i j) := by
  have hh := both_sym g.q ht
  simp only [firstKind, g.linearized_compatibility ht, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [g.torsion l j i, g.torsion l k i, g.torsion l k j,
    g.change_sym ht l j i, g.change_sym ht l k i, g.change_sym ht l k j,
    g.sq l i, hh l i]
  linear_combination (both g.q T k l * g.G l i j + g.q k l * g.change T l i j) *
    (two_half (R := R))

/-- The constant and linear coefficients of Γ(q + ε h). -/
theorem connection_derivative {T : Tensor R} (ht : Sym T) (a i j : I) :
    (∑ k, (g.b a k, -T a k) ⋆
      (firstKind C g.q k i j, firstKind C (both g.q T) k i j)) =
      (g.G a i j, g.change T a i j) := by
  have bh : act g.b (both g.q T) = act T g.q := by
    rw [both_act, ← act_assoc, g.inverse, delta_act, sym_transpose g.sq]
  have x :
      (∑ k, g.b a k * ∑ l, both g.q T k l * g.G l i j) =
      ∑ k, T a k * ∑ l, g.q k l * g.G l i j := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp_rw [← sum_mul]
    exact sum_congr rfl fun l _ => congrArg (· * g.G l i j) (congrFun (congrFun bh a) l)
  apply Prod.ext
  · simp only [Prod.fst_sum, jetMul, lower_first]
    exact sum_hit _ _ g.inverse (fun l => g.G l i j) a
  · simp only [Prod.snd_sum, jetMul, lower_first, g.lower_first_change ht, sum_add_distrib, mul_add,
      neg_mul, sum_neg_distrib]
    rw [x, sum_hit _ _ g.inverse (fun l => g.change T l i j) a]
    abel

#print axioms linearized_compatibility
#print axioms connection_derivative
end ADM.Metric
