import OscillatorCombined
import OscillatorLoop

/-! # The local unitaries implement the automorphism on bounded pulses -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


def inFrame (m : ℝ) (L : R) (V : Line) : Line where
  act t := ((evolve m L).trans (V.act t)).trans (evolve m (-L))
  zero x := by
    simp only [LinearIsometryEquiv.trans_apply,V.zero,evolve_add,neg_add_cancel,evolve_zero]
  add t s x := by
    simp only [LinearIsometryEquiv.trans_apply,evolve_add,add_neg_cancel,evolve_zero,V.add]

theorem spin_first {m : ℝ} (hm : 0 < m) (L f : R) (p : P) :
    position m (rotate m L (f,0)).1 (spin (m • L) p) +
    momentum m (rotate m L (f,0)).2 (spin (m • L) p) =
    spin (m • L) (position m f p) := by
  rw [spin_position hm]
  simp only [rotate,turn,mul_zero,smul_zero,sub_zero,zero_add,momentum,Axis.rise_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,field_smul,smul_mul_assoc,d_smul,Complex.ofReal_inv]
  module

theorem frame_derivative {m : ℝ} (hm : 0 < m) (L f : R) (p : P) :
    HasDerivAt (fun t => (inFrame m L
      (line hm (rotate m L (f,0)).1 (rotate m L (f,0)).2)).act t (embed p))
      ((-Complex.I) • embed (field ((-amp m) • f)*p)) 0 := by
  have e := deriv_map (evolve m (-L))
    (W_derivative hm (rotate m L (f,0)).1 (rotate m L (f,0)).2 (spin (m • L) p))
  rw [spin_first hm,←evolve_embed,←evolve_embed,map_smul,evolve_add,
    neg_add_cancel,evolve_zero,position_apply,map_smul] at e
  rw [field_smul,smul_mul_assoc,map_smul,Complex.ofReal_neg,neg_smul,neg_smul,smul_neg,neg_neg]
  exact e

theorem evolve_first {m : ℝ} (hm : 0 < m) (L f : R) (ψ : Space) :
    evolve m L (pulse m (f,0) ψ) = pulse m (rotate m L (f,0)) (evolve m L ψ) := by
  let X := rotate m L (f,0)
  have e := (inFrame m L (line hm X.1 X.2)).coordinate (frame_derivative hm L f) 1 ψ
  change evolve m (-L) (W m ((1:ℝ) • X.1) ((1:ℝ) • X.2) (evolve m L ψ)) =
    U ((1:ℝ) • (-amp m) • f) ψ at e
  rw [one_smul,one_smul,one_smul,←W_position] at e
  change evolve m L (W m f 0 ψ) = _
  rw [←e,evolve_add,add_neg_cancel,evolve_zero]
  rfl

theorem quarter {m : ℝ} (hm : 0 < m) (g : R) :
    rotate m ((Real.pi/2/m) • (1:R)) (m • g,0) = (0,g) := by
  rw [turn_uniform,mul_div_cancel₀ _ hm.ne',Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp only [zero_smul,smul_zero,sub_zero,one_smul,zero_add,inv_smul_smul₀ hm.ne']

theorem evolve_second {m : ℝ} (hm : 0 < m) (L g : R) (ψ : Space) :
    evolve m L (pulse m (0,g) ψ) = pulse m (rotate m L (0,g)) (evolve m L ψ) := by
  let K := (Real.pi/2/m) • (1:R)
  have ht := quarter hm g
  change rotate m K (m • g,0) = _ at ht
  obtain ⟨x,rfl⟩ := (evolve m K).surjective ψ
  rw [←ht,←evolve_first hm,evolve_add,evolve_add,rotate_add hm,evolve_first hm]

theorem evolve_pulse {m : ℝ} (hm : 0 < m) (L : R) (X : R × R) (ψ : Space) :
    evolve m L (pulse m X ψ) = pulse m (rotate m L X) (evolve m L ψ) := by
  obtain ⟨f,g⟩ := X
  have he := evolve_first hm L f (pulse m (0,g) ψ)
  rw [evolve_second hm] at he
  have hs (A B : R × R) (x : Space) :
      pulse m A (pulse m B x) =
        Complex.exp (-Complex.I * symp A.1 A.2 B.1 B.2 / 2) • pulse m (A+B) x :=
    W_add hm _ _ _ _ _
  have hu : (f,(0:R)) + (0,g) = (f,g) := by simp
  have hr : rotate m L (f,0) + rotate m L (0,g) = rotate m L (f,g) := by
    simp only [rotate,turn,mul_zero,smul_zero,sub_zero,zero_add,add_zero]
    apply Prod.ext <;> simp [sub_eq_add_neg, add_comm]
  rw [hs,hs,map_smul,hr,hu] at he
  have hk := turn_symp hm (circle (m • L)) (f,0) (0,g)
  change symp (rotate m L (f,0)).1 (rotate m L (f,0)).2
    (rotate m L (0,g)).1 (rotate m L (0,g)).2 = _ at hk
  rw [hk] at he
  exact smul_right_injective _ (Complex.exp_ne_zero _) he

#print axioms frame_derivative
#print axioms evolve_first
#print axioms evolve_second
#print axioms evolve_pulse
end ADM.Quantum.HalfFock.Oscillator
