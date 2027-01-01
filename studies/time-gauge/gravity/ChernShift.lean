import ChernBase

/-! # Spatial shift variation of gravitational Chern–Simons

For an arbitrary connection in a commuting three-dimensional chart the
response to the connection transport law is a sum of total derivatives.
The Levi-Civita transport formula and periodic Stokes then imply the result
for the smooth metric without imposing any field equation.
-/
noncomputable section
namespace ADM.Chern
open Finset
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

namespace Shift
variable {A : Type} [CommRing A]

private theorem swap (P F : Tensor A) : tr P F = tr F P := by
  simp only [tr,diag,act]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

private theorem assoc (P F H : Tensor A) : tr (act P F) H = tr P (act F H) :=
  congrArg diag (act_assoc P F H)

private theorem rotate (P F H : Tensor A) : tr (act P F) H = tr F (act H P) := by
  rw [assoc,swap P,assoc]

private theorem plus (P F H : Tensor A) : tr (P + F) H = tr P H + tr F H :=
  add_pair P F (transpose H)

private theorem minus (P F H : Tensor A) : tr (P - F) H = tr P H - tr F H :=
  sub_pair P F (transpose H)

private theorem plus' (P F H : Tensor A) : tr P (F + H) = tr P F + tr P H :=
  pair_add P (transpose F) (transpose H)

private theorem minus' (P F H : Tensor A) : tr P (F - H) = tr P F - tr P H :=
  pair_sub P (transpose F) (transpose H)

private theorem scale (P F : Tensor A) (c : A) : tr (c • P) F = c * tr P F :=
  scale_pair P (transpose F) c

private theorem tr_neg (P F : Tensor A) : tr (-P) F = -tr P F := by
  simp [tr,neg_act,diag]

private theorem tr_zero (P : Tensor A) : tr 0 P = 0 := by simp [tr,zero_act,diag]

variable [Algebra ℝ A] (C : Chart A) (G : Connection A) (U : Vec A)

/-- Covariant derivative of an endomorphism. -/
def D (i : I) (P : Tensor A) :=
  dT C i P + act (slice G i) P - act P (slice G i)

/-- Frame change in the shift law, including the derivative of the shift. -/
def generator := transpose (jac C U) + ∑ a, U a • slice G a

/-- The shift splits into a change of frame and contraction of curvature. -/
theorem decompose (i : I) :
    rateSlice C U G i = D C G i (generator C G U) + ∑ a, U a • curvature C G a i := by
  simp only [rateSlice,flow_sum,D,generator,curvature,dT_add,dT_sum,dT_scale,act_add,add_act,
    act_sum,sum_act,act_scale,scale_act,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib,jac]
  abel

theorem bianchi (i j k : I) :
    D C G i (curvature C G j k) + D C G j (curvature C G k i) +
      D C G k (curvature C G i j) = 0 := by
  simp only [D,curvature,dT_add,dT_sub,dT_act,act_add,add_act,act_sub,sub_act,act_assoc,
    dT_commute C _ j i,dT_commute C _ k i,dT_commute C _ k j]
  abel

theorem trace_derivative (i : I) (P F : Tensor A) :
    C.d i (tr P F) = tr (D C G i P) F + tr P (D C G i F) := by
  have h : C.d i (tr P F) = tr (dT C i P) F + tr P (dT C i F) :=
    dT_pair i P (transpose F)
  rw [h,D,D,minus,plus,minus',plus',rotate,assoc]
  abel

private theorem diag_zero (i : I) : curvature C G i i = 0 := by simp [curvature]

private theorem reverse (i j : I) : curvature C G i j = -curvature C G j i := by
  unfold curvature
  abel

/-- In three dimensions the six off-diagonal contributions cancel in
pairs by the trace symmetry, before integration. -/
theorem interior_zero :
    cyc (fun i j k => tr (∑ a, U a • curvature C G a i) (curvature C G j k)) = 0 := by
  simp only [cyc,Fin.sum_univ_three,plus,scale,diag_zero,tr_zero,reverse C G 1 0,
    reverse C G 2 1,reverse C G 0 2,tr_neg,mul_zero,zero_add,add_zero]
  rw [swap (curvature C G 1 2) (curvature C G 0 1),
    swap (curvature C G 2 0) (curvature C G 0 1),
    swap (curvature C G 1 2) (curvature C G 2 0)]
  ring

theorem response_exact :
    response C G (connectionRate C U G) =
      cyc (fun i j k => C.d i (tr (generator C G U) (curvature C G j k))) := by
  have h := congrArg (tr (generator C G U)) (bianchi C G 0 1 2)
  rw [plus',plus',swap _ 0,tr_zero] at h
  have e := interior_zero C G U
  simp only [cyc] at e
  simp only [response,cyc,slice_rate,decompose,plus,trace_derivative C G]
  linear_combination e - h

end Shift

open TorusSpace

theorem response_shift (m : Metric chart) (U : Vec R) :
    avg (response chart m.G (m.change (m.shiftT U))) = 0 := by
  rw [m.connection_rate,Shift.response_exact]
  simp only [cyc,map_add,stokes,add_zero]

#print axioms Shift.decompose
#print axioms Shift.bianchi
#print axioms Shift.trace_derivative
#print axioms Shift.interior_zero
#print axioms Shift.response_exact
#print axioms response_shift
end ADM.Chern
