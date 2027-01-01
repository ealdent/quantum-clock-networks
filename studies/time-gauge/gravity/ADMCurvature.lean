import ADMTransport

/-!
# The curvature rate under the shift

The coordinate connection itself is not a tensor. Starting with the
checked rate of that connection, the second and third derivatives of
the shift cancel from the curvature rate. Contracting gives the
ordinary Lie derivative of the Ricci tensor.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

def curvature (C : Chart R) (G : Connection R) (i j : I) : Tensor R :=
  dT C i (slice G j) - dT C j (slice G i) +
  act (slice G i) (slice G j) - act (slice G j) (slice G i)

def dCurvature (C : Chart R) (G X : Connection R) (i j : I) : Tensor R :=
  dT C i (slice X j) - dT C j (slice X i) +
  act (slice X i) (slice G j) + act (slice G i) (slice X j) -
  act (slice X j) (slice G i) - act (slice G j) (slice X i)

def contract (F : I → I → Tensor R) : Tensor R :=
  fun i j => ∑ k, F k i k j

variable (C) (U : Vec R) (G X : Connection R)

theorem curvature_contraction (ht : ∀ i j k, G i j k = G i k j) :
    contract (curvature C G) = ricci C G := by
  ext i j
  have tr : ∑ k, dT C i (slice G k) k j = jac C (trace G) i j := by
    simp only [dT, jac, slice, trace, diag, map_sum]
    exact sum_congr rfl fun k _ => by rw [ht k k j]
  have p :
      ∑ k, act (slice G i) (slice G k) k j = ∑ k, act (G k) (slice G k) i j := rfl
  simp only [contract, curvature, Pi.sub_apply, Pi.add_apply, sum_sub_distrib, sum_add_distrib,
    ricci, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tr, trace_act G _ ht, p]
  change (∑ k, C.d k (G k i j)) - jac C (trace G) i j +
    (∑ k, trace G k * G k i j) - (∑ k, act (G k) (slice G k) i j) = _
  simp only [dT]
  abel

theorem dcurvature_contraction (ht : ∀ i j k, G i j k = G i k j)
    (hx : ∀ i j k, X i j k = X i k j) :
    contract (dCurvature C G X) = ricciChange C G X := by
  ext i j
  have tr : ∑ k, dT C i (slice X k) k j = jac C (trace X) i j := by
    simp only [dT, jac, slice, trace, diag, map_sum]
    exact sum_congr rfl fun k _ => by rw [hx k k j]
  have p :
      ∑ k, act (slice X i) (slice G k) k j = ∑ k, act (X k) (slice G k) i j := rfl
  have p' :
      ∑ k, act (slice G i) (slice X k) k j =
      ∑ k, act (transpose (slice G k)) (X k) i j := by
    simp only [act, slice, transpose]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun l _ => by rw [ht l i]
  simp only [contract, dCurvature, Pi.sub_apply, Pi.add_apply, sum_sub_distrib, sum_add_distrib,
    ricciChange, component, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tr,
    trace_act G _ ht, trace_act X _ hx, p, p']
  simp only [dT, slice]
  abel

/-- The ordinary tensor transport formula, with a change on each index. -/
def transport (C : Chart R) (U : Vec R) (F : I → I → Tensor R) (i j : I) : Tensor R :=
  flow C U (F i j) +
  (∑ a, jac C U i a • F a j) + (∑ a, jac C U j a • F i a) +
  act (F i j) (transpose (jac C U)) - act (transpose (jac C U)) (F i j)

set_option maxHeartbeats 1200000 in
theorem curvature_rate (i j : I) :
    dCurvature C G (connectionRate C U G) i j = transport C U (curvature C G) i j := by
  have e : (∑ k, C.d i (jac C U j k) • slice G k) =
      ∑ k, C.d j (jac C U i k) • slice G k :=
    sum_congr rfl fun k _ => by rw [jac, jac, C.commute i j]
  simp only [dCurvature, slice_rate, rateSlice, transport, curvature, dT_sub, dT_add, dT_sum,
    dT_scale, dT_act, dT_flow, flow_sub, flow_add, flow_act, act_sub, act_add, sub_act, add_act,
    sum_act, act_sum, scale_act, act_scale, act_assoc, smul_add, smul_sub, sum_add_distrib,
    sum_sub_distrib, e, dT_commute C _ i j]
  abel

theorem contraction_rate (F : I → I → Tensor R) :
    contract (transport C U F) = lie C U (contract F) := by
  ext i j
  have e : (∑ k, ∑ a, jac C U k a * F a i k j) =
      ∑ k, ∑ a, jac C U a k * F k i a j := sum_comm
  simp only [contract, transport, flow, lie_eq, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, act, transpose, sum_add_distrib, sum_sub_distrib, dir_sum, e,
    mul_sum, sum_mul]
  rw [add_sub_right_comm, add_sub_right_comm, add_sub_cancel_right]
  congr 1
  · congr 1
    exact sum_comm
  · exact sum_comm

theorem Metric.ricci_rate (g : Metric C) :
    ricciChange C g.G (g.change (g.shiftT U)) = lie C U (ricci C g.G) := by
  rw [g.connection_rate, ← dcurvature_contraction C _ _ g.torsion (connection_sym U _ g.torsion),
    ← curvature_contraction C _ g.torsion]
  have e : dCurvature C g.G (connectionRate C U g.G) = transport C U (curvature C g.G) :=
    funext fun i => funext fun j => curvature_rate C U g.G i j
  rw [e, contraction_rate]

#print axioms curvature_contraction
#print axioms dcurvature_contraction
#print axioms curvature_rate
#print axioms contraction_rate
#print axioms Metric.ricci_rate
end ADM
