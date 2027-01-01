import OrderAlgebra

/-! # Prescribed lapses as frozen half-density profiles -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

def Here (z : Q) (A B : Op) := ∀ p, (A p).val z = (B p).val z

variable {z : Q} {A B : Op}

theorem Here.right (h : Here z A B) (a : L) :
    Here z (br A (mult a)) (br B (mult a)) := by
  intro p
  simp only [br_apply,Submodule.coe_sub,Pi.sub_apply,mult_apply,h _]

theorem Here.tilt (h : Here z A B) (k : ℂ) (a : L) :
    Here z (Response.tilt k a A) (Response.tilt k a B) := by
  intro p
  simp only [Response.tilt,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,h _,h.right a _,(h.right a).right a _]

theorem Here.frame (h : Here z A B) (c a m : ℝ) :
    Here z (Response.frame c a m A) (Response.frame c a m B) :=
  ((h.tilt _ _).tilt _ _).tilt _ _

theorem Theory.there (T : Theory) (N : R) (z : Q) (t : ℝ) :
    Here (path z t) (Half.halfH T.u T.Λ (N * sigma z)) (ex (-t) • H T.u T.Λ N) := by
  intro p
  have e : region.read (path z t) (Half.lapse (N * sigma z)) = Real.exp (-t) • N := by
    rw [Half.read_lapse]
    change N * sigma z * nu (path z t) = _
    rw [path_nu,mul_smul_comm,mul_assoc,mul_comm (sigma z),nu_sigma,mul_one]
  rw [Half.halfH,localH_at,e,H_smul]
  simp only [ex,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,smul_eq_mul]

theorem Theory.frozen (T : Theory) (N : R) (p : Wave) (z : Q) (t : ℝ) :
    (conj t (T.op N) p).val z =
      (dressed t T.c T.a T.m T.u T.Λ (N*sigma z) p).val z := by
  rw [dressed_eq,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    conj_act,conj_act,(T.there N z t).frame T.c T.a T.m]
  rw [frame,tilt_smul,tilt_smul,tilt_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,←mul_assoc,ex_add,add_neg_cancel,ex_zero,one_mul]
  rfl

#print axioms Here.frame
#print axioms Theory.there
#print axioms Theory.frozen
end Order

end ADM.Quantum.Response
