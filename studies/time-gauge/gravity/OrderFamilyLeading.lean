import OrderFamilyGap

/-! # The leading normal on every pure pair of degrees -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

theorem Block.leading (h : Block S n p) (N : R) (e : Block S n q)
    (k : readout (Family.leading B) N p = view q) :
    Small S (n+2) (act (B.op N) p - q) := by
  apply by_spectrum (S.space.sub_mem (S.normal _ h.mem) e.mem)
    (finite.sub_mem (finite_op B _ h.poly) e.poly)
  have b := remainder_spectrum B N h.eigen
  rw [k] at b
  simp only [map_sub,e.eigen _,map_smul]
  exact b

theorem Pure.index (h : Pure S n l p) : Pure S n l (shift S.α p) := by
  refine ⟨S.index _ h.mem,fun j => ?_⟩
  rw [shift_at]
  exact ⟨(h.atIndex j).1.scale _,(h.atIndex j).2.scale _⟩

def weight (B : Theory) (n l : ℤ) : ℂ :=
  (B.m:ℂ)*l + Complex.I * (rateH B.c:ℂ) * n / 3

def mu (S : Sector B) (n l : ℤ) := weight B n l + S.offset

def slope (S : Sector B) := Complex.I * (rateH B.c:ℂ) * S.step / 3

theorem weight_affine (S : Sector B) (n l : ℤ) (j : ℕ) :
    weight B (S.base j+n) l = mu S n l + slope S * ((j:ℂ)-S.α) := by
  unfold mu slope weight Sector.base baseDegree
  rw [←S.balance]
  push_cast
  ring

theorem weight_nonzero (S : Sector B) (hn : 0 < n) (l : ℤ) : mu S n l ≠ 0 := by
  have k : (mu S n l).im = rateH B.c * (n:ℝ) / 3 := by
    simp [mu,weight,Complex.mul_re,Complex.mul_im]
  intro h
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h,Complex.zero_im] at k
  exact (div_ne_zero (mul_ne_zero B.speed a) (by norm_num : (3:ℝ) ≠ 0)) k.symm

theorem unit_action {w : Wave} (B : Theory) (e : Joint n l w) (z : Q) :
    (leading B (1 * sigma z) w).val z = (scalarK w).val z + weight B n l * w.val z := by
  rw [one_mul,leading,limitNormal,drift,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,w_add,w_add,w_smul,w_smul,
    e.scalar,e.metric,scalarK_at,weight,exponentH,rateH]
  push_cast
  ring

#print axioms Block.leading
#print axioms weight_affine
#print axioms weight_nonzero
#print axioms unit_action
end Family
end Order

end ADM.Quantum.Response
