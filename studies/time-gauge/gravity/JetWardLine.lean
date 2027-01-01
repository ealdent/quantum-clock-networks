import PeriodicSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-! # One-axis density actions on an arbitrary real module -/

noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace
set_option synthInstance.maxHeartbeats 135000
set_option maxHeartbeats 1200000

abbrev d : Module.End ℝ R := (chart.d 0).toLinearMap
abbrev s := sn 0
abbrev c := cs 0

theorem ds : d s = c := by
  change chart.d 0 (sn 0) = _
  rw [d_sn,if_pos rfl]

theorem dc : d c = -s := by
  change chart.d 0 (cs 0) = _
  rw [d_cs,if_pos rfl]

theorem d_one : d 1 = 0 := Derivation.map_one_eq_zero _
theorem d_mul (u v : R) : d (u*v) = d u*v + u*d v := by
  change chart.d 0 (u*v) = _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  change u*d v + v*d u = _
  ring

/-- A small real algebra of trigonometric tests along coordinate zero. -/
inductive Trig : R → Prop
  | zero : Trig 0
  | one : Trig 1
  | sin : Trig s
  | cos : Trig c
  | add {u v} : Trig u → Trig v → Trig (u+v)
  | neg {u} : Trig u → Trig (-u)
  | mul {u v} : Trig u → Trig v → Trig (u*v)

theorem Trig.diff {u} (h : Trig u) : Trig (d u) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | one => rw [d_one]; exact .zero
  | sin => rw [ds]; exact .cos
  | cos => rw [dc]; exact .neg .sin
  | add _ _ ih ik => rw [map_add]; exact .add ih ik
  | neg _ ih => rw [map_neg]; exact .neg ih
  | mul h g ih ik => rw [d_mul]; exact .add (.mul ih g) (.mul h ik)

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

structure Line where
  m : R →ₐ[ℝ] Module.End ℝ V
  p : Module.End ℝ V
  diff : ∀ u x, p (m u x) = m u (p x) + m (d u) x

variable {V}
namespace Line
variable (A : Line V)

theorem mult (a b : R) (x : V) : A.m a (A.m b x) = A.m (a*b) x := by
  rw [map_mul,Module.End.mul_apply]

def rho (w : ℝ) (a : R) (x : V) := A.m a (A.p x) + w • A.m (d a) x

theorem rho_const (w : ℝ) (x : V) : A.rho w 1 x = A.p x := by
  rw [rho,d_one,map_one,map_zero,LinearMap.zero_apply,smul_zero,add_zero]
  rfl

theorem compose (w : ℝ) (a b : R) (x : V) :
    A.rho w a (A.rho w b x) = A.m (a*b) (A.p (A.p x)) +
      (1+w) • A.m (a*d b) (A.p x) + w • A.m (d a*b) (A.p x) +
      w • A.m (a*d (d b)) x + (w*w) • A.m (d a*d b) x := by
  simp only [rho,LinearMap.map_add,LinearMap.map_smul,A.diff,A.mult]
  module

theorem second (w : ℝ) (a b : R) (x : V) :
    A.rho w a (A.rho w b x) + A.rho w b (A.rho w a x) -
      (A.rho w 1 (A.rho w (a*b) x) + A.rho w (a*b) (A.rho w 1 x)) =
    (2*w*(w-1)) • A.m (d a*d b) x := by
  simp only [A.compose,d_mul,d_one,map_add,map_zero,one_mul,mul_one,mul_zero,zero_mul,
    LinearMap.add_apply,LinearMap.zero_apply,mul_comm b a,mul_comm b (d a),
    mul_comm (d b) a,mul_comm (d b) (d a),mul_comm b (d (d a))]
  module

#print axioms Trig.diff
#print axioms second
end Line
end ADM.Quantum.JetWard
