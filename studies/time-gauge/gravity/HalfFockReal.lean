import HalfFockForm

/-! # The real polynomial algebra and restriction of the expectation -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

def realPolys : Subalgebra ℝ P where
  carrier := {p | adj p = p}
  add_mem' := by
    intro p q hp hq
    exact (map_add adj p q).trans (congrArg₂ (· + ·) hp hq)
  mul_mem' := by
    intro p q hp hq
    exact (adj_mul p q).trans (congrArg₂ (· * ·) hp hq)
  algebraMap_mem' c := ext fun _ => Complex.conj_ofReal c

theorem real_iff (p : P) : p ∈ realPolys ↔ ∀ h, (p.val h).im = 0 := by
  constructor
  · intro e h
    have a : adj p = p := e
    have k : conj (p.val h) = p.val h := congrFun (congrArg Subtype.val a) h
    exact Complex.conj_eq_iff_im.mp k
  · intro h
    exact ext (fun x => Complex.conj_eq_iff_im.mpr (h x))

def realField (f : R) : realPolys := ⟨field f,adj_field f⟩

def realExpect : ↥realPolys →ₗ[ℝ] ℝ where
  toFun p := (expect p.val).re
  map_add' p q := by
    change (expect (p.val+q.val)).re = _
    rw [map_add,Complex.add_re]
  map_smul' c p := by
    change (expect ((c:ℂ) • p.val)).re = c * (expect p.val).re
    rw [map_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem realExpect_coe (p : realPolys) : (realExpect p : ℂ) = expect p.val := by
  have e : adj p.val = p.val := p.property
  have he := expect_adj p.val
  rw [e] at he
  apply Complex.ext
  · rfl
  · exact (Complex.conj_eq_iff_im.mp he.symm).symm

theorem realExpect_one : realExpect 1 = 1 := by
  change (expect 1).re = 1
  rw [expect_one,Complex.one_re]

theorem realCovariance (f g : R) : realExpect (realField f * realField g) = avg (f*g) := by
  change (expect (field f * field g)).re = _
  rw [covariance,Complex.ofReal_re]

theorem realExpect_faithful (p : realPolys) (hp : p ≠ 0) : 0 < realExpect (p*p) := by
  have e : adj p.val = p.val := p.property
  have h := form_pos (p:=p.val) (fun h => hp (Subtype.ext h))
  rw [form_apply,e] at h
  exact h

#print axioms real_iff
#print axioms realExpect_coe
#print axioms realExpect_one
#print axioms realCovariance
#print axioms realExpect_faithful
end ADM.Quantum.HalfFock
