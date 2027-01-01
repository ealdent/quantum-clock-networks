import ResponsePair

/-! # Exact operator decomposition of the dilated half-density kinetic term -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Wheeler.Poly (ev gamma kin)
local notation "v₀" => region.calculus.value

theorem gamma_poly (z : Q) (r : R) (t : ℝ) (p q : Poly L) :
    ev (v₀ (path z t)) (gamma (Half.halfGamma r) p q) =
      Real.exp (-3*t) * ev (v₀ z) (gamma (Half.halfGamma r) (labels t p) (labels t q)) +
      (Real.exp (-t)-Real.exp (-3*t)) *
        ev (v₀ z) (gamma (scalarNormal r).N (labels t p) (labels t q)) := by
  induction p with
  | lit => simp [labels]
  | atom a =>
    induction q with
    | atom b => exact gamma_dilation z r t a b
    | lit => simp [labels]
    | add _ _ h k =>
      simp only [labels,Poly.ev_gamma_add_right] at h k ⊢
      rw [h,k]
      ring
    | mul _ _ h k =>
      simp only [labels,Poly.ev_gamma_mul_right,labels_ev] at h k ⊢
      rw [h,k]
      ring
  | add _ _ h k =>
    rw [labels,Poly.ev_gamma_add_left,Poly.ev_gamma_add_left,Poly.ev_gamma_add_left,h,k]
    ring
  | mul _ _ h k =>
    rw [labels,Poly.ev_gamma_mul_left,Poly.ev_gamma_mul_left,
      Poly.ev_gamma_mul_left,labels_ev,labels_ev,h,k]
    ring

theorem kin_poly (z : Q) (r : R) (t : ℝ) (p : Poly L) :
    ev (v₀ (path z t)) (kin (Half.halfGamma r) p) =
      Real.exp (-3*t) * ev (v₀ z) (kin (Half.halfGamma r) (labels t p)) +
      (Real.exp (-t)-Real.exp (-3*t)) * ev (v₀ z) (kin (scalarNormal r).N (labels t p)) := by
  induction p with
  | lit | atom => simp [labels]
  | add _ _ h k =>
    rw [labels,Poly.ev_kin_add,Poly.ev_kin_add,Poly.ev_kin_add,h,k]
    ring
  | mul _ _ h k =>
    rw [labels,Poly.ev_kin_mul,Poly.ev_kin_mul,Poly.ev_kin_mul,labels_ev,labels_ev,h,k,
      gamma_poly]
    ring

def ex (x : ℝ) : ℂ := Real.exp x

theorem kinetic_pre (r : R) (t : ℝ) (p : Wave) :
    pre t (Half.halfK r p) =
      ex (-3*t) • Half.halfK r (pre t p) +
      (ex (-t) - ex (-3*t)) • kinetic r (pre t p) := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [pre_at,pre_wave]
  have h : (region.normal (lapseKernel (Half.lapse r)) 0).N = Half.halfGamma r := rfl
  have h0 : (region.normal (lapseKernel (Half.lapse r)) 0).U = 0 := rfl
  have h1 : (scalarNormal r).U = 0 := rfl
  unfold Half.halfK kinetic
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Calculus.H_wave,ex]
  simp only [Domain.wave,Domain.amp,Poly.ev_H,h,h0,h1,HJ.value_zero,kin_poly,Complex.ofReal_neg,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_zero]
  ring

theorem kinetic_conj (r : R) (t : ℝ) :
    conj t (Half.halfK r) = ex (-t) • kinetic r + ex (-3*t) • gravity r := by
  apply LinearMap.ext
  intro p
  have h : pre t (pre (-t) p) = p := LinearMap.congr_fun (pre_inverse t) p
  change pre t (Half.halfK r (pre (-t) p)) = _
  rw [kinetic_pre,h]
  apply Subtype.ext
  funext z
  simp only [gravity,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms gamma_poly
#print axioms kin_poly
#print axioms kinetic_pre
#print axioms kinetic_conj

end ADM.Quantum.Response
