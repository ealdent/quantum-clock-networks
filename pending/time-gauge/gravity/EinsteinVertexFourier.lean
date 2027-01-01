import EinsteinVertexMap
import EinsteinVertexMean
import EinsteinVertexForm

/-! Spatial derivative symbols and the six-term angular factor for any
closed triangle. No averaging over directions or polarizations. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT
open LocalHessian (sine cosine)

def plane (p : Lattice) (A : Tensor ℝ) : Connection ℝ := fun i j k => (p i:ℝ) * A j k

def factor (A B C : Tensor ℝ) (q r : Lattice) : ℝ :=
  kernel (1/2 : ℝ) A (plane q B) (plane r C)

def angular (p q r : Lattice) (A B C : Tensor ℝ) : ℝ :=
  factor A B C q r + factor A C B r q + factor B A C p r +
  factor B C A r p + factor C A B p q + factor C B A q p

theorem tensor_eval (p : Lattice) (A : Tensor ℝ) (a : ℝ) (x : Point) :
    map₂ (eval x).toRingHom (tensor p A a) = eval x (sine p a) • A := by
  funext i j
  simp only [map₂,tensor,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_smul,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem gradient_eval (p : Lattice) (A : Tensor ℝ) (a : ℝ) (x : Point) :
    map₃ (eval x).toRingHom (gradient (tensor p A a)) = eval x (cosine p a) • plane p A := by
  funext i j k
  simp only [map₃,gradient,tensor,dT,Derivation.map_smul,d_sine,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_smul,Pi.smul_apply,smul_eq_mul,plane]
  ring

theorem ordered_mode (p q r : Lattice) (A B C : Tensor ℝ) (a b c : ℝ) :
    ordered (tensor p A a) (tensor q B b) (tensor r C c) =
      factor A B C q r * avg (sine p a * cosine q b * cosine r c) := by
  have e : kernel (half R) (tensor p A a) (gradient (tensor q B b)) (gradient (tensor r C c)) =
      factor A B C q r • (sine p a * cosine q b * cosine r c) := by
    apply eval_ext
    intro x
    have h : (eval x).toRingHom (half R) = 1/2 := (eval x).commutes (1/2)
    rw [show ∀ f, eval x f = (eval x).toRingHom f from fun _ => rfl,
      map_kernel,h,tensor_eval,gradient_eval,gradient_eval,kernel_mul₁,kernel_mul₂,kernel_mul₃]
    rw [map_smul,smul_eq_mul,map_mul,map_mul,factor]
    ring
  rw [ordered,e,map_smul,smul_eq_mul]

theorem vertex_closed {p q r : Lattice} (h : p+q+r = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (A B C : Tensor ℝ) (a b c : ℝ) :
    vertex (tensor p A a) (tensor q B b) (tensor r C c) =
      angular p q r A B C * (Real.sin (a+b+c)/4) := by
  simp only [vertex,ordered_mode]
  rw [mean_closed h hp hq hr,mean_closed (by rw [add_right_comm,h]) hp hr hq,
    mean_closed (by rw [add_comm q p,h]) hq hp hr,
    mean_closed (by rw [add_comm _ p,← add_assoc,h]) hq hr hp,
    mean_closed (by rw [add_assoc,add_comm r _,h]) hr hp hq,
    mean_closed (by rw [add_comm r q,add_comm _ p,← add_assoc,h]) hr hq hp]
  rw [show a+c+b = a+b+c by ring,show b+a+c = a+b+c by ring,
    show b+c+a = a+b+c by ring,show c+a+b = a+b+c by ring,show c+b+a = a+b+c by ring]
  unfold angular
  ring

theorem plane_nsmul (p : Lattice) (n : ℕ) (A : Tensor ℝ) :
    plane (n • p) A = (n:ℝ) • plane p A := by
  funext i j k
  simp only [plane,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    smul_eq_mul,mul_assoc]

theorem factor_nsmul (A B C : Tensor ℝ) (q r : Lattice) (n : ℕ) :
    factor A B C (n • q) (n • r) = (n:ℝ)^2 * factor A B C q r := by
  rw [factor,plane_nsmul,plane_nsmul,kernel_mul₂,kernel_mul₃,factor,pow_two,mul_assoc]

theorem angular_nsmul (p q r : Lattice) (A B C : Tensor ℝ) (n : ℕ) :
    angular (n • p) (n • q) (n • r) A B C = (n:ℝ)^2 * angular p q r A B C := by
  simp only [angular,factor_nsmul,mul_add]

#print axioms ordered_mode
#print axioms vertex_closed
#print axioms angular_nsmul
end ADM.Quantum.EinsteinVertex
