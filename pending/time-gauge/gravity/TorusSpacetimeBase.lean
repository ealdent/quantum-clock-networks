import TorusHomogeneous
import ExpandingFourthTensor

/-! # Canonical slice and a signed unit normal with arbitrary shift -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


theorem diag_plus (A B : Tensor R) : diag (A+B) = diag A + diag B := by
  simp [diag,sum_add_distrib]

theorem diag_minus (A B : Tensor R) : diag (A-B) = diag A - diag B := by
  simp [diag,sum_sub_distrib]

theorem diag_scale (u : R) (A : Tensor R) : diag (u • A) = u * diag A := by
  simp only [diag,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem diag_unit : diag (delta : Tensor R) = 3 := by simp [diag,delta,I]

theorem diag_cyclic (A B : Tensor R) : diag (act A B) = diag (act B A) := by
  unfold diag act
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem diag_pair (A : Tensor R) {B : Tensor R} (hB : Sym B) :
    diag (act A B) = pair A B := by
  unfold diag act pair
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [hB k i]

/-- Spatial data at a time. No constraint or evolution law is included.
The momentum is the actual contravariant density. The signed lapse N and
its smooth reciprocal U determine the unit normal. -/
structure Leaf where
  m : Metric chart
  w : ADM.State R
  N : R
  U : R
  X : Vec R
  unit : N * U = 1

namespace Leaf
variable (f : Leaf)

theorem reverse : f.U * f.N = 1 := (mul_comm _ _).trans f.unit
theorem cancel (a : R) : f.N * (f.U * a) = a := by rw [← mul_assoc,f.unit,one_mul]
theorem cancel' (a : R) : f.U * (f.N * a) = a := by rw [← mul_assoc,f.reverse,one_mul]

def L := act f.w.P f.m.q
def A := f.m.w • (f.L - (half R * diag f.L) • delta)
def K := act f.m.q f.A
def S := diag f.A
def a := f.U • grad chart f.N
def raised := applyVec f.m.b f.a
def J := f.U • jac chart f.X
def Hess := jac chart (grad chart f.N) - lowerConn f.m.G (grad chart f.N)
def D := f.U • f.Hess - ricci chart f.m.G
def d := pair f.m.b f.D

theorem diag_L : diag f.L = f.m.tau f.w := by
  rw [L,diag_pair _ f.m.sq,pair_comm]
  rfl

theorem S_eq : f.S = -(half R * f.m.w * diag f.L) := by
  rw [S,A,diag_scale,diag_minus,diag_scale,diag_unit]
  apply eval_ext
  intro x
  simp only [map_mul,map_ofNat,map_sub,map_neg,show eval x (half R) = 1/2 from rfl]
  ring

theorem commute : act f.A f.L = act f.L f.A := by
  rw [A,scale_act,act_scale,sub_act,act_sub,scale_act,act_scale,delta_act,act_delta]

theorem K_eq : f.K = f.m.w • (ADM.both f.m.q f.w.P - (half R * diag f.L) • f.m.q) := by
  rw [K,A,act_scale,act_sub,act_scale,act_delta,both_act,sym_transpose f.m.sq]
  rfl

theorem K_sym : Sym f.K := by
  rw [K_eq]
  intro i j
  simp only [Pi.smul_apply,Pi.sub_apply,both_sym _ f.w.sym i j,f.m.sq i j]

theorem up_K : act f.m.b f.K = f.A := by rw [K,← act_assoc,f.m.inverse,delta_act]

theorem A_sym : act (transpose f.A) f.m.q = f.K := by
  have he := sym_transpose f.K_sym
  rwa [K,transpose_act,sym_transpose f.m.sq] at he

theorem KA_sym : Sym (act f.K f.A) := by
  have he : transpose (act f.K f.A) = act f.K f.A := by
    rw [transpose_act,sym_transpose f.K_sym,K,← act_assoc,f.A_sym]
    rfl
  exact fun i j => congrFun (congrFun he j) i

theorem hess_sym : Sym f.Hess := by
  intro i j
  simp only [Hess,jac,grad,Pi.sub_apply,lowerConn,chart.commute i j]
  exact congrArg (_ - ·) (sum_congr rfl fun k _ => by rw [f.m.torsion k i j])

theorem D_sym : Sym f.D := by
  intro i j
  simp only [D,Pi.sub_apply,Pi.smul_apply,f.hess_sym i j,
    Response.Fourth.symmetric_ricci f.m i j]

theorem grad_lapse (i : I) : f.N * f.a i = chart.d i f.N := f.cancel _
theorem grad_shift (i j : I) : f.N * f.J i j = chart.d i (f.X j) := f.cancel _
theorem diag_J : f.N * diag f.J = chart.div f.X := by
  rw [J,diag_scale,f.cancel]
  rfl

end Leaf

#print axioms Leaf.K_sym
#print axioms Leaf.KA_sym
#print axioms Leaf.D_sym

end ADM.Quantum.TorusAtlas.Spacetime
