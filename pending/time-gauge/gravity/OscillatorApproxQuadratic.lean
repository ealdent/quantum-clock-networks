import OscillatorApproxModes

/-! # Weak quadratic limit for rapidly oscillating lapses -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


private theorem second_limit (p q : P) (f : R) :
    Tendsto (fun n => form p (d (HJ.mode n * (HJ.mode n * f)) q)) atTop
      (𝓝 ((1/2:ℂ) * form p (d f q))) := by
  have a := (tendsto_const_nhds (x := embed p)).inner (𝕜 := ℂ) (high_square_down q f)
  simpa only [inner_smul_right,embed_inner] using a

/-- A single rapid mode tends weakly to zero. Its local number operator
squared tends on the common core, as a form, to half of the total number
operator. All cross terms are controlled before taking the limit. -/
theorem number_square (p q : P) :
    Tendsto (fun n => form (number (HJ.mode n) (number (HJ.mode n) p)) q)
      atTop (𝓝 ((1/2:ℂ) * form (number 1 p) q)) := by
  induction p using creation_induction generalizing q with
  | const z =>
    simp only [number_lit,map_zero,LinearMap.zero_apply,mul_zero]
    exact tendsto_const_nhds
  | add p r ih ik =>
    simp only [map_add,LinearMap.add_apply,mul_add]
    exact (ih q).add (ik q)
  | scale c p ih =>
    simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    rw [mul_left_comm]
    exact (ih q).const_mul _
  | step f p ih =>
    have a := second_limit p q f
    have e := mixed_zero p q f
    have b := (a.add e).add (e.add (ih (d f q)))
    simp only [number_rise,one_mul,map_add,LinearMap.add_apply,rise_form,mul_add]
    simpa only [add_zero,zero_add] using b

theorem number_cost (p : P) :
    Tendsto (fun n => ‖embed (number (HJ.mode n) p)‖ ^ 2) atTop
      (𝓝 ((1/2:ℝ) * (form p (number 1 p)).re)) := by
  have b := (Complex.continuous_re.tendsto _).comp (number_square p p)
  have e (n : ℕ) : ‖embed (number (HJ.mode n) p)‖ ^ 2 =
      (form (number (HJ.mode n) p) (number (HJ.mode n) p)).re := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner]
    rfl
  simp only [Function.comp_def,number_symmetric] at b
  simp only [e]
  convert b using 2
  · rw [number_symmetric]
  · simp

#print axioms number_square
#print axioms number_cost
end ADM.Quantum.HalfFock.Oscillator.Approx
