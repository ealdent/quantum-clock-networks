import TorusShortElements

/-! # Measuring the relative frequency by a quarter-turn of the detector -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (balanced balanced_unit balanced_amplitude half_sq)
variable {A : Family} {α β : Labels} {L K : ℝ} {p q : ℝ → ↥neutral}

def quad (p q : ℝ → ↥neutral) (h : ℝ) := balanced (p h) (q h) Complex.I

def coeff : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem enter {x y : ↥neutral} (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) :
    ⟪y,balanced x y 1⟫_ℂ = coeff := by
  have he : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  rw [balanced,one_smul,inner_smul_right,inner_add_right,he,zero_add,
    inner_self_eq_norm_sq_to_K,hy,coeff]
  norm_num

theorem combine {y : ℝ × ℝ → ↥neutral} (hp : Tendsto
    (fun z : ℝ × ℝ => ⟪p z.1,y z⟫_ℂ) zoom (𝓝 ((L:ℂ)*coeff))) (hq : Tendsto
    (fun z : ℝ × ℝ => ⟪q z.1,y z⟫_ℂ) zoom (𝓝 ((K:ℂ)*coeff))) :
    Tendsto (fun z : ℝ × ℝ => ⟪quad p q z.1,y z⟫_ℂ) zoom
      (𝓝 (((L:ℂ) - Complex.I * (K:ℂ))/2)) := by
  have he : coeff ^ 2 = (1:ℂ)/2 := by
    rw [coeff,← Complex.ofReal_pow,half_sq]; norm_num
  simp only [quad,balanced,inner_smul_left,inner_add_left,Complex.conj_ofReal,Complex.conj_I]
  have h := (hp.add (hq.const_mul (-Complex.I))).const_mul coeff
  have eg : coeff * ((L:ℂ) * coeff + -Complex.I * ((K:ℂ) * coeff)) =
      ((L:ℂ) - Complex.I * (K:ℂ))/2 := by
    linear_combination ((L:ℂ) - Complex.I * (K:ℂ)) * he
  rw [eg] at h
  exact h

theorem scan_derivative (A : Family) (κ s : ℝ) (p x : ℝ → ↥neutral) {h : ℝ} (hh : 0 < h)
    (v : ℝ) :
    let y := propagator A κ s h v (x h)
    HasDerivAt (scan A κ s p x h) (2 * κ *
      (⟪p h,(A h).H (s+h*v) y⟫_ℂ * conj ⟪p h,y⟫_ℂ).im) v := by
  let t := s+h*v
  have he : HasDerivAt (fun u => s+h*u) h v := by
    simpa using ((hasDerivAt_id' v).const_mul h).const_add s
  refine ((TorusRead.read_derivative (A h) (κ/h) s t (p h) (x h)).comp v he).congr_deriv ?_
  dsimp only [propagator,t]
  rw [Path.derivative,ContinuousLinearMap.mul_apply,Path.generator_apply,inner_smul_right,
    Complex.inner]
  simp only [mul_assoc,neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.im_ofReal_mul]
  field_simp

#print axioms enter
#print axioms combine
#print axioms scan_derivative

end ADM.Quantum.TorusAtlas.Clip.Short
