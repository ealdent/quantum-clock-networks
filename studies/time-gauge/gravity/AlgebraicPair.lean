import AlgebraicCoordinate
import AlgebraicSupport
import HJProbe

/-! # An inverse on the common kernel of two local deformations -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 185000

variable (B f : R) (a : L) (p : Wave) (z : Q)

theorem multiplier (h : S B (B*f) p = 0) :
    (S B (B*f) (mult a p)).val z =
    -Complex.I * ((region.calculus.value z ((deform B (B*f)).S a):ℂ) * p.val z) := by
  have e := LinearMap.congr_fun (shift_mult (deform B (B*f)) a) p
  rw [S] at h
  rw [br_apply,h,map_zero,sub_zero,LinearMap.smul_apply] at e
  rw [S,e,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mult_apply]

theorem away {s : R} (hs : s * B = 0) (h : S B (B*f) p = 0) :
    S B (B*f) (mult (region.constant s * a) p) = 0 := by
  apply Subtype.ext
  funext q
  rw [multiplier _ _ _ _ _ h,support_factor hs,Complex.ofReal_zero,zero_mul,mul_zero]
  rfl

def test (r : R) : L := region.constant r * metric.q 0 0

theorem test_value :
    region.calculus.value z ((deform B (B*f)).S (test f)) =
      avg (f * lie chart ((g z).metricShift B (B*f)) (g z).q 0 0) := by
  rw [(deform B (B*f)).value]
  change pairing (region.mom z (test f)) ((deform B (B*f)).X z) = _
  rw [← region.euler,deform_X,test,Region.velocity_mul,
    Region.velocity_const,Region.read_const,zero_mul,zero_add,velocity_q,
    project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
  rfl

def Free (b : R) (q : Wave) : Prop :=
  S b (b * sn 0) q = 0 ∧ S b (b * cs 0) q = 0

theorem Free.outside {b s : R} {q : Wave} (h : Free b q) (hs : s * b = 0) (d : L) :
    Free b (mult (region.constant s * d) q) :=
  ⟨away b _ d q hs h.1,away b _ d q hs h.2⟩

theorem pair_action (h : Free B p) :
    S B (B * sn 0) (mult (test (sn 0)) p) + S B (B * cs 0) (mult (test (cs 0)) p) =
      (2 * Complex.I * (avg (B^2):ℂ)) • p := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_add,Pi.add_apply,multiplier _ _ _ _ _ h.1,multiplier _ _ _ _ _ h.2,
    test_value,test_value,← mul_add,← add_mul,← Complex.ofReal_add,← map_add,
    metric_pair,neg_mul (2:R) (B^2),two_mul (B^2),map_neg,map_add,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

theorem free_mem (h : Free B p) (hb : 0 < avg (B^2)) (W : Submodule ℂ Wave)
    (hs : ∀ q, S B (B * sn 0) q ∈ W) (hc : ∀ q, S B (B * cs 0) q ∈ W) : p ∈ W := by
  have e := W.add_mem (hs (mult (test (sn 0)) p)) (hc (mult (test (cs 0)) p))
  rw [pair_action B p h] at e
  have hn : (2 * Complex.I * (avg (B^2):ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hb.ne')
  have v := W.smul_mem (2 * Complex.I * (avg (B^2):ℂ))⁻¹ e
  rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at v

#print axioms multiplier
#print axioms away
#print axioms test_value
#print axioms Free.outside
#print axioms pair_action
#print axioms free_mem
end ADM.Quantum.Algebraic
