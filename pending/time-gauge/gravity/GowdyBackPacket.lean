import GowdyBackPolar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A finite noncommutative wave and its exact operator primitive

Only finite linear combinations of fixed elements of a real algebra are
used. Every derivative is tested against all real algebraic linear forms,
which separate elements even if the operators have no assigned topology.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

theorem separate {a b : A} (h : ∀ L : A →ₗ[ℝ] ℝ, L a = L b) : a = b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  rw [map_sub,h L,sub_self]

structure Packet (ι A : Type*) where
  u : ι → Wave
  a : ι → A

namespace Packet
variable (P : Packet ι A)

def lin (f : Wave → Field) (p : ℝ × ℝ) : A := ∑ i, f (P.u i) p • P.a i

def quad (f : Wave → Wave → Field) (p : ℝ × ℝ) : A :=
  ∑ i, ∑ j, f (P.u i) (P.u j) p • (P.a i * P.a j)

def phi := P.lin Wave.field
def vel := P.lin (fun a => dt a.field)
def grad := P.lin (fun a => dx a.field)
def gamma := P.quad Wave.mix

def rate (p : ℝ × ℝ) := (p.1/2) • (P.vel p * P.vel p + P.grad p * P.grad p)
def spatial (p : ℝ × ℝ) := (p.1/2) • (P.vel p * P.grad p + P.grad p * P.vel p)

private theorem product (f g : Wave → Field) (p : ℝ × ℝ) :
    P.lin f p * P.lin g p = ∑ i, ∑ j,
      (f (P.u i) p * g (P.u j) p) • (P.a i * P.a j) := by
  rw [lin,lin,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem rate_eq (p : ℝ × ℝ) : P.rate p = P.quad Wave.rate p := by
  simp only [rate,quad,Wave.rate,vel,grad,product,smul_add,smul_smul,Finset.smul_sum,
    mul_add,add_smul,Finset.sum_add_distrib]

theorem spatial_eq (p : ℝ × ℝ) : P.spatial p = P.quad Wave.spatial p := by
  simp only [spatial,quad,Wave.spatial,vel,grad,product,smul_add,smul_smul,Finset.smul_sum,
    mul_add,add_smul,Finset.sum_add_distrib]

theorem base : P.gamma (1,0) = 0 := by simp [gamma,quad,Wave.mix_base]

theorem phi_periodic {t : ℝ} (ht : 0 < t) (x : ℝ) :
    P.phi (t,x+2*Real.pi) = P.phi (t,x) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [(P.u i).periodic t ht x]

theorem gamma_jump {t : ℝ} (ht : 0 < t) (x : ℝ) :
    P.gamma (t,x+2*Real.pi) - P.gamma (t,x) = P.gamma (1,2*Real.pi) := by
  conv_rhs => rw [← sub_zero (P.gamma _), ← P.base]
  simp only [gamma,quad,← Finset.sum_sub_distrib,← sub_smul,Wave.mix_jump _ _ ht x]

theorem lin_test (L : A →ₗ[ℝ] ℝ) (f : Wave → Field) (p : ℝ × ℝ) :
    L (P.lin f p) = ∑ i, f (P.u i) p * L (P.a i) := by
  simp only [lin,map_sum,map_smul,smul_eq_mul]

theorem quad_test (L : A →ₗ[ℝ] ℝ) (f : Wave → Wave → Field) (p : ℝ × ℝ) :
    L (P.quad f p) = ∑ i, ∑ j, f (P.u i) (P.u j) p * L (P.a i * P.a j) := by
  simp only [quad,map_sum,map_smul,smul_eq_mul]

theorem phi_t (L : A →ₗ[ℝ] ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun u => L (P.phi (u,p.2))) (L (P.vel p)) p.1 := by
  simp only [phi,vel,lin_test]
  exact HasDerivAt.fun_sum fun i _ => ((P.u i).smooth.regular.t p hp).mul_const _

theorem phi_x (L : A →ₗ[ℝ] ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun y => L (P.phi (p.1,y))) (L (P.grad p)) p.2 := by
  simp only [phi,grad,lin_test]
  exact HasDerivAt.fun_sum fun i _ => ((P.u i).smooth.regular.x p hp).mul_const _

theorem wave_eq (L : A →ₗ[ℝ] ℝ) : Solves (fun p => L (P.phi p)) := by
  intro p hp
  have ht (z : ℝ × ℝ) (hz : 0 < z.1) :
      dt (fun p => L (P.phi p)) z = L (P.vel z) := (P.phi_t L z hz).deriv
  have hx (z : ℝ × ℝ) (hz : 0 < z.1) :
      dx (fun p => L (P.phi p)) z = L (P.grad z) := (P.phi_x L z hz).deriv
  have htt : dt (fun p => L (P.vel p)) p = L (P.lin (fun a => dt (dt a.field)) p) := by
    simp only [dt,vel,lin_test]
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((P.u i).smooth.regular.tt p hp).mul_const (L (P.a i)))).deriv
  have hxx : dx (fun p => L (P.grad p)) p = L (P.lin (fun a => dx (dx a.field)) p) := by
    simp only [dx,grad,lin_test]
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((P.u i).smooth.regular.xx p hp).mul_const (L (P.a i)))).deriv
  rw [wave,dt_congr (g := fun z => L (P.vel z)) ht p hp,
    dx_congr (g := fun z => L (P.grad z)) hx p hp,ht p hp,htt,hxx]
  simp only [vel,lin_test,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have e := (P.u i).solves p hp
  unfold wave at e
  linear_combination L (P.a i) * e

theorem gamma_t (L : A →ₗ[ℝ] ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun u => L (P.gamma (u,p.2))) (L (P.rate p)) p.1 := by
  simp only [gamma,rate_eq,quad_test]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((P.u i).mix_t (P.u j) p hp).mul_const _

theorem gamma_x (L : A →ₗ[ℝ] ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun y => L (P.gamma (p.1,y))) (L (P.spatial p)) p.2 := by
  simp only [gamma,spatial_eq,quad_test]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((P.u i).mix_x (P.u j) p hp).mul_const _

#print axioms phi_t
#print axioms phi_x
#print axioms wave_eq
#print axioms gamma_t
#print axioms gamma_x
#print axioms gamma_jump
end Packet
end ADM.Gowdy.Back
