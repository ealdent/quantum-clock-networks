import Frontiers.time_gauge.extensions.SingleModel
import Mathlib.Analysis.Matrix.Order

/-! Identical independent preparations and a shared phase lottery.
Use density matrices throughout, including singular states. -/
namespace SizeTest
open Complex Matrix SizeRead
open scoped ComplexOrder MatrixOrder
noncomputable section

abbrev LocalState := Matrix (Fin 3) (Fin 3) ℂ

def density {X : Type} [Fintype X] (ρ : Matrix X X ℂ) :=
  ρ.PosSemidef ∧ ρ.trace = 1

def iid (ρ : LocalState) : Test := kroneckerMap (fun x y => x*y) ρ ρ
def ket (a : Triple) : LocalState := ((mass a : ℂ)⁻¹) • vecMulVec a (star a)
def expect (E A : Test) := (A * E).trace.re

theorem iid_density {ρ : LocalState} (h : density ρ) : density (iid ρ) := by
  refine ⟨?_,by rw [iid,trace_kronecker,h.2,one_mul]⟩
  let r := CFC.sqrt ρ
  have u : rᴴ * r = ρ := by
    rw [show rᴴ = r from (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ h.1.nonneg
  have t := posSemidef_conjTranspose_mul_self (iid r)
  rw [iid,conjTranspose_kronecker,← mul_kronecker_mul,u] at t
  exact t

theorem ket_density {a : Triple} (n : a ≠ 0) : density (ket a) := by
  have m := mass_pos n
  have p : (0:ℂ) ≤ (mass a:ℂ)⁻¹ := by
    rw [← ofReal_inv,nonneg_iff,ofReal_re,ofReal_im]
    exact ⟨by positivity,rfl⟩
  have s : a ⬝ᵥ star a = (mass a:ℂ) := by
    simp [dotProduct,Fin.sum_univ_succ,mass,mul_conj',add_assoc]
  exact ⟨(posSemidef_vecMulVec_self_star a).smul p, by
    rw [ket,trace_smul,trace_vecMulVec,s,smul_eq_mul,inv_mul_cancel₀ (ofReal_ne_zero.mpr m.ne')]⟩

theorem iid_ket (a : Triple) :
    iid (ket a) = (((mass a:ℂ)^2)⁻¹) • vecMulVec (joint a) (star (joint a)) := by
  ext i j : 2
  simp only [iid,ket,kroneckerMap_apply,smul_apply,smul_eq_mul,vecMulVec_apply,
    Pi.star_apply,joint,star_mul',← inv_pow]
  ring

theorem rank_eval (E : Test) (w : Joint) :
    expect E (vecMulVec w (star w)) = form E w := by
  rw [expect,trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,form]

theorem expect_ket (E : Test) (a : Triple) :
    expect E (iid (ket a)) = prob E a := by
  rw [prob,← rank_eval,iid_ket,expect,expect,Matrix.smul_mul,trace_smul,smul_eq_mul,
    inv_mul_eq_div,← ofReal_pow,div_ofReal_re]

def middle (a : Triple) : Test :=
  (2⁻¹:ℂ) • (iid (ket a) + iid (ket (tune Real.pi a)))

theorem middle_density {a : Triple} (n : a ≠ 0) : density (middle a) := by
  have p := iid_density (ket_density n)
  have q := iid_density (ket_density (tuned_ne Real.pi n))
  have pos : (0:ℂ) ≤ 2⁻¹ := by
    rw [← ofReal_ofNat (n:=2),← ofReal_inv,nonneg_iff,ofReal_re,ofReal_im]
    norm_num
  refine ⟨(p.1.add q.1).smul pos,?_⟩
  rw [middle,trace_smul,trace_add,p.2,q.2,smul_eq_mul]
  norm_num

theorem middle_value {E : Test} (h : Allowed E) (a : Triple) :
    expect E (middle a) = offset E a := by
  have u := shared h (fun _ => 0) a 1
  rw [fixed_clock h,fixed_clock h,← expect_ket,← expect_ket] at u
  rw [expect,middle,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,smul_eq_mul,
    inv_mul_eq_div,div_ofNat_re,add_re]
  exact u

theorem expect_sub (E A B : Test) :
    expect E (A-B) = expect E A - expect E B := by
  rw [expect,expect,expect,Matrix.sub_mul,trace_sub,sub_re]

end
end SizeTest
