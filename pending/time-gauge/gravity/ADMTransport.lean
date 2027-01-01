import ADMLie
import ADMLevi

/-! # Metric and connection under a spatial deformation

The connection includes second derivatives of the shift. We check its
rate against the same linearized Levi-Civita equation used to vary H.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

def rateSlice (C : Chart R) (U : Vec R) (G : Connection R) (k : I) : Tensor R :=
  flow C U (slice G k) + (∑ a, jac C U k a • slice G a) +
  act (slice G k) (transpose (jac C U)) - act (transpose (jac C U)) (slice G k) +
  dT C k (transpose (jac C U))

def connectionRate (C : Chart R) (U : Vec R) (G : Connection R) : Connection R :=
  fun i k j => rateSlice C U G k i j

theorem slice_rate (U : Vec R) (G : Connection R) (k : I) :
    slice (connectionRate C U G) k = rateSlice C U G k := rfl

theorem connection_sym (U : Vec R) (G : Connection R)
    (h : ∀ i j k, G i j k = G i k j) (i j k : I) :
    connectionRate C U G i j k = connectionRate C U G i k j := by
  simp only [connectionRate, rateSlice, flow, slice, Finset.sum_apply, act, transpose,
    jac, dT, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e (l m : I) : (∑ a, C.d l (U a) * G i a m) = ∑ a, G i m a * C.d l (U a) :=
    sum_congr rfl fun a _ => by rw [h i a m, mul_comm]
  rw [h i j k, C.commute j k, e, e]
  have f : (∑ a, C.d a (U i) * G a j k) = ∑ a, C.d a (U i) * G a k j :=
    sum_congr rfl fun a _ => by rw [h a j k]
  rw [f]
  abel

theorem dir_const (U : Vec R) (c : ℝ) : C.dir U (constR R c) = 0 := by
  simp [Electric.Chart.dir, d_const]

theorem dir_one (U : Vec R) : C.dir U 1 = 0 := by simp [Electric.Chart.dir]

theorem flow_delta (U : Vec R) : flow C U delta = 0 := by
  ext i j
  simp [flow, Electric.Chart.dir, delta, apply_ite]

theorem flow_sum (U : Vec R) (A : Tensor R) :
    flow C U A = ∑ k, U k • dT C k A := by
  ext i j
  simp only [flow, dT, Electric.Chart.dir, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

namespace Metric
variable (g : Metric C) (U : Vec R)

def shiftT : Tensor R := both g.b (lie C U g.q)

theorem shiftT_sym : Sym (g.shiftT U) := both_sym _ (lie_sym C U _ g.sq)
theorem lower_shift : both g.q (g.shiftT U) = lie C U g.q := both_cancel _ _ g.reverse _

theorem inv_rate : -(g.shiftT U) = up C U g.b := by
  have h := congrArg (flow C U) g.inverse
  rw [flow_act, flow_delta] at h
  have f := congrArg (fun A => act A g.b) h
  simp only [add_act, act_assoc, g.reverse, act_delta, zero_act] at f
  rw [shiftT, both_act, sym_transpose g.sb, lie_eq, up, eq_neg_of_add_eq_zero_left f]
  simp only [add_act, act_add, act_assoc, g.reverse, act_delta]
  rw [← act_assoc g.b g.q, g.inverse, delta_act]
  abel

theorem flow_trace :
    pair g.b (flow C U g.q) = ∑ k, U k * (2 * trace g.G k) := by
  rw [flow_sum, pair_sum]
  apply sum_congr rfl
  intro k _
  rw [pair_mul, dq, pair_add, pair_act_right, sym_transpose g.sq, g.inverse, pair_delta,
    pair_act, sym_transpose g.sq, g.reverse, pair_delta]
  have e (X : Tensor R) : diag (transpose X) = diag X := rfl
  rw [e, two_mul]
  rfl

theorem vol_rate : g.dv (g.shiftT U) = densityRate C U g.v := by
  have h : pair g.q (g.shiftT U) = pair g.b (lie C U g.q) := by
    rw [shiftT, pair_both _ _ _ g.sb, pair_comm]
    rw [both_act, sym_transpose g.sb, ← act_assoc, g.inverse, delta_act]
  rw [dv, h, lie_eq, pair_add, pair_add, flow_trace, pair_act_right,
    sym_transpose g.sq, g.inverse, pair_delta, pair_act, sym_transpose g.sq, g.reverse, pair_delta]
  have e : diag (transpose (jac C U)) = C.div U := rfl
  rw [e, densityRate]
  change half R * g.v * ((∑ k, U k * (2 * trace g.G k)) + C.div U + C.div U) =
    C.dir U g.v + C.div U * g.v
  have vol : C.dir U g.v = g.v * ∑ k, U k * trace g.G k := by
    simp only [Electric.Chart.dir, g.parallel, trace, diag, slice, mul_sum, mul_left_comm g.v]
  have d : (∑ k, U k * (2 * trace g.G k)) = 2 * ∑ k, U k * trace g.G k := by
    simp only [mul_sum, mul_left_comm (2:R)]
  rw [vol, d]
  linear_combination (g.v * ((∑ k, U k * trace g.G k) + C.div U)) * (two_half (R := R))

theorem invvol_rate : g.dw (g.shiftT U) = C.dir U g.w - C.div U * g.w := by
  have h := congrArg (C.dir U) g.volume
  rw [C.dir_mul, dir_one] at h
  have d := g.reciprocal_change (g.shiftT U)
  rw [vol_rate, densityRate] at d
  linear_combination g.w * d - g.w * h -
    (g.dw (g.shiftT U) - C.dir U g.w + C.div U * g.w) * g.volume

theorem connection_metric (k : I) :
    dT C k (lie C U g.q) =
      act (transpose (slice g.G k)) (lie C U g.q) + act (lie C U g.q) (slice g.G k) +
      (act g.q (rateSlice C U g.G k) + act (transpose (rateSlice C U g.G k)) g.q) := by
  simp only [lie_eq, rateSlice, dT_add, dT_flow, dT_act, dT_transpose, g.dq,
    flow_add, flow_act, flow_transpose, transpose_add, transpose_sub, transpose_act,
    transpose_transpose, transpose_sum, transpose_scale, act_add, add_act, act_sub, sub_act,
    sum_act, act_sum, act_scale, scale_act, act_assoc, smul_add, sum_add_distrib]
  abel

/-- The linearized metric equation uniquely fixes a torsion-free
connection variation. -/
theorem connection_unique {X Y : Connection R}
    (hx : ∀ i j k, X i j k = X i k j) (hy : ∀ i j k, Y i j k = Y i k j)
    (e : ∀ k, act g.q (slice X k) + act (transpose (slice X k)) g.q =
      act g.q (slice Y k) + act (transpose (slice Y k)) g.q) : X = Y := by
  let D := fun a b c => ∑ l, g.q a l * (X l b c - Y l b c)
  have sym (i j k : I) : D i j k = D i k j :=
    sum_congr rfl fun l _ => by rw [hx l j k, hy l j k]
  have skew (i j k : I) : D i j k + D k j i = 0 := by
    have h := congrFun (congrFun (e j) i) k
    have swap (Z : Connection R) :
        act (transpose (slice Z j)) g.q i k = ∑ l, g.q k l * Z l j i :=
      sum_congr rfl fun l _ => by rw [g.sq k l, mul_comm]; rfl
    simp only [Pi.add_apply, swap] at h
    simp only [act, slice] at h
    simp only [D, mul_sub, sum_sub_distrib]
    linear_combination h
  have zero (i j k : I) : D i j k = 0 := by
    have h : 2 * D i j k = 0 := by
      linear_combination skew i j k - sym k j i - skew k i j + sym j i k +
        skew j k i - sym i k j
    calc
      _ = half R * (2 * D i j k) := by rw [← mul_assoc, mul_comm _ (2:R), two_half, one_mul]
      _ = 0 := by rw [h, mul_zero]
  funext a b c
  apply sub_eq_zero.mp
  have h := sum_hit _ _ g.inverse (fun l => X l b c - Y l b c) a
  change (∑ k, g.b a k * D k b c) = _ at h
  rw [← h]
  simp [zero]

theorem connection_rate : g.change (g.shiftT U) = connectionRate C U g.G := by
  apply g.connection_unique (g.change_sym (g.shiftT_sym U)) (connection_sym U g.G g.torsion)
  intro k
  have h := g.lower_deriv (g.shiftT U) k
  rw [lower_connection _ (g.shiftT_sym U), lower_shift, g.connection_metric] at h
  rw [slice_rate]
  exact (add_left_cancel h).symm

end Metric
#print axioms Metric.inv_rate
#print axioms Metric.vol_rate
#print axioms Metric.connection_rate
end ADM
