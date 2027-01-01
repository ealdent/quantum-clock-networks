import OscillatorLine

/-! # Derivative of the joint Weyl line without assuming norm differentiability -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


theorem product_derivative {A B : ℝ → Unitary} {x a b : Space}
    (ha : HasDerivAt (fun t => A t x) a 0) (hb : HasDerivAt (fun t => B t x) b 0)
    (h₁ : ∀ v, A 0 v = v) (h₂ : ∀ v, B 0 v = v) (hc : Continuous (fun t => A t b)) :
    HasDerivAt (fun t => A t (B t x)) (a+b) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at ha hb ⊢
  simp only [h₁,h₂,zero_add] at ha hb ⊢
  have hu : Tendsto (fun t : ℝ => A t b) (𝓝[≠] 0) (𝓝 b) := by
    simpa only [h₁] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hv : Tendsto (fun t : ℝ => A t (t⁻¹ • (B t x - x))) (𝓝[≠] 0) (𝓝 b) := by
    refine hu.congr_dist ?_
    simp only [Isometry.dist_eq (LinearIsometryEquiv.isometry _)]
    simpa only [dist_self] using (tendsto_const_nhds (x:=b)).dist hb
  refine (ha.add hv).congr' (Eventually.of_forall fun t => ?_)
  simp only [←Complex.coe_smul t⁻¹,map_smul,map_sub,←smul_add]
  congr 1
  abel

theorem W_split {m : ℝ} (hm : 0 < m) (f g : R) (t : ℝ) (ψ : Space) :
    Complex.exp ((t:ℂ)^2*(Complex.I*B f g/2)) •
      W m (t • f) 0 (W m 0 (t • g) ψ) = W m (t • f) (t • g) ψ := by
  rw [W_add hm,symp,B_zero,sub_zero,B_smul_left,B_smul,add_zero,zero_add,
    smul_smul,←Complex.exp_add,show (t:ℂ)^2*(Complex.I*B f g/2) +
      -Complex.I*(t*(t*B f g))/2 = 0 by ring,Complex.exp_zero,one_smul]

theorem W_derivative {m : ℝ} (hm : 0 < m) (f g : R) (p : P) :
    HasDerivAt (fun t : ℝ => W m (t • f) (t • g) (embed p))
      (Complex.I • embed (position m f p + momentum m g p)) 0 := by
  have hc (x : Space) : Continuous (fun t : ℝ => W m (t • f) 0 x) := by
    simp_rw [W_position,smul_comm (-amp m)]
    exact strong_line _ _
  have h := product_derivative (A:=fun t : ℝ => W m (t • f) 0)
    (B:=fun t : ℝ => W m 0 (t • g)) (W_position_deriv m f p) (W_momentum_deriv m g p)
    (fun v => by simp only [zero_smul,W_zero]) (fun v => by simp only [zero_smul,W_zero]) (hc _)
  have he := ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.fun_pow 2).mul_const
    (Complex.I*B f g/2)).cexp).fun_smul h
  simpa [W_split hm,smul_add] using he

def line {m : ℝ} (hm : 0 < m) (f g : R) : Line where
  act t := W m (t • f) (t • g)
  zero x := by rw [zero_smul,zero_smul,W_zero]
  add t s x := by
    rw [W_add hm,symp,B_smul_left,B_smul,B_smul_left g,B_smul,B_symm g f,sub_self,
      mul_zero,zero_div,Complex.exp_zero,one_smul,add_smul,add_smul]

#print axioms product_derivative
#print axioms W_derivative
#print axioms line
end ADM.Quantum.HalfFock.Oscillator
