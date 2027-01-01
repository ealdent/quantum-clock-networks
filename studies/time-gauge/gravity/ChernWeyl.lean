import ChernBase

/-! # Pointwise conformal cancellation of the Chern–Simons response

In the contraction with a connection change, raise the second curvature
index. The resulting tensor is skew. This eliminates the symmetric
part of the lowered connection change, leaving one term which vanishes
under cyclic summation by the first Bianchi identity.
-/
noncomputable section
namespace ADM.Chern
open Finset TorusSpace
set_option maxHeartbeats 850000

variable {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A} (m : Metric C)

/-- The first Bianchi identity follows directly from zero torsion. -/
private theorem bianchi_cyc (a i j k : I) :
    curvature C m.G j k a i + curvature C m.G k i a j + curvature C m.G i j a k = 0 := by
  have hi (x : I) := m.torsion x k i
  have hj (x : I) := m.torsion x k j
  have hk (x : I) := m.torsion x j i
  simp only [curvature, Pi.sub_apply, Pi.add_apply, dT, slice, act, hi, hj, hk]
  abel

/-- Commute two coordinate derivatives on the parallel inverse metric. -/
private theorem raised_skew (j k : I) :
    act (curvature C m.G j k) m.b + transpose (act (curvature C m.G j k) m.b) = 0 := by
  have db (l : I) : dT C l m.b =
      -(act (slice m.G l) m.b + act m.b (transpose (slice m.G l))) :=
    eq_neg_of_add_eq_zero_left (m.db l)
  have dneg (l : I) (T : Tensor A) : dT C l (-T) = -dT C l T := by
    ext i a
    simp [dT]
  calc
    _ = dT C k (dT C j m.b) - dT C j (dT C k m.b) := by
      rw [db j, db k]
      simp only [curvature, transpose_act, sym_transpose m.sb, transpose_sub, transpose_add,
        dneg, dT_add, dT_act, dT_transpose, db, act_neg, neg_act, act_add, add_act,
        sub_act, act_assoc]
      abel
    _ = 0 := by rw [dT_commute, sub_self]

private theorem pair_skew {X Y B : Tensor A} (hs : Sym (X-Y))
    (ha : B + transpose B = 0) : pair X (transpose B) = pair Y (transpose B) := by
  have h := congrArg (pair (X-Y)) ha
  rw [pair_add, pair_transpose, sym_transpose hs, pair_zero, ← two_mul] at h
  apply sub_eq_zero.mp
  rw [← sub_pair, pair_transpose, sym_transpose hs]
  calc
    _ = 1 * pair (X-Y) B := (one_mul _).symm
    _ = 0 := by rw [← two_half (R := A), mul_comm (2:A), mul_assoc, h, mul_zero]

private def remnant (f : A) (i : I) : Tensor A := fun a l => C.d l f * m.q a i

/-- For δq = f q, the lowered connection change differs from fₗ qₐᵢ
by a tensor symmetric in the indices a and l. -/
private theorem lowered_symm (f : A) (i : I) :
    Sym (slice (m.changeLow (f • m.b)) i - remnant m f i) := by
  have low (l : I) : m.lowered (f • m.b) l = C.d l f • m.q := by
    rw [Metric.lowered, m.cov_scale, m.cov_inverse, smul_zero, zero_add,
      both_mul, m.lower_inverse]
  intro a l
  simp only [slice, Metric.changeLow, low, remnant, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [m.sq l a, m.sq i l, m.sq i a]
  linear_combination (C.d l f * m.q a i - C.d a f * m.q l i) * (two_half (R := A))

private theorem contract_remnant (f : A) (i : I) (F : Tensor A) :
    pair (remnant m f i) (transpose (act F m.b)) = ∑ a, C.d a f * F a i := by
  have e : act (act F m.b) m.q = F := by rw [act_assoc, m.inverse, act_delta]
  unfold pair
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [← congrFun (congrFun e a) i]
  change (∑ l, C.d a f * m.q l i * act F m.b a l) =
    C.d a f * ∑ l, act F m.b a l * m.q l i
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by ring

private theorem contract_weyl (f : A) (i j k : I) :
    tr (slice (m.change (f • m.b)) i) (curvature C m.G j k) =
      ∑ a, C.d a f * curvature C m.G j k a i := by
  change pair (act m.b (slice (m.changeLow (f • m.b)) i)) (transpose (curvature C m.G j k)) = _
  rw [pair_comm, pair_act, ← transpose_act, pair_comm, pair_skew (lowered_symm m f i)
    (raised_skew m j k), contract_remnant]

theorem response_weyl_chart (f : A) :
    response C m.G (m.change (f • m.b)) = 0 := by
  simp only [response, cyc, contract_weyl, ← sum_add_distrib, ← mul_add,
    bianchi_cyc, mul_zero, sum_const_zero]

set_option synthInstance.maxHeartbeats 150000 in
theorem response_weyl (m : Metric chart) (f : R) :
    response chart m.G (m.change (f • m.b)) = 0 :=
  response_weyl_chart m f

#print axioms response_weyl_chart
#print axioms response_weyl
end ADM.Chern
