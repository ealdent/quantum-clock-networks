import OscillatorProfileDecode

/-! # The bounded tests co-transform with the clock and reference -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Readout

/-- Transport by the spatial generator at one point of a curve. -/
def Carried (X : Vec R) (u : ℝ → Space) : Prop :=
  ∃ p, u 0 = embed p ∧ HasDerivAt u ((-Complex.I) • embed (D X p)) 0

theorem probe_carried (X : Vec R) (z : ℂ) (f : R) :
    Carried X (fun t : ℝ => probe z (f + t • transport X f)) := by
  refine ⟨1 + z • field f,by simp only [probe,zero_smul,add_zero,map_add,map_smul],?_⟩
  have d := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.smul_const
    (z • embed (field (transport X f)))).const_add (probe z f)
  simp only [Complex.ofReal_one,one_smul] at d
  convert d using 1
  · funext t
    simp only [probe,field_add,field_smul,map_smul,map_add]
    module
  · rw [map_add,D_one,zero_add,map_smul,D_field,map_smul,map_smul,smul_comm z,
      smul_smul (-Complex.I),neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem packet_carried (X : Vec R) (m c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ) :
    Carried X (fun t : ℝ => packet m c (σ₀ + t • transport X σ₀) (σ + t • transport X σ)) :=
  ⟨_,by simp only [zero_smul,add_zero,packet_state,state_core],packet_covariant X m c h₀ h⟩

variable {X : Vec R} {u v : ℝ → Space}

theorem Carried.pair (hu : Carried X u) (hv : Carried X v) :
    HasDerivAt (fun t => ⟪u t,v t⟫_ℂ) 0 0 := by
  obtain ⟨p,hp,d⟩ := hu
  obtain ⟨q,hq,e⟩ := hv
  have a := d.inner ℂ e
  rw [hp,hq,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,
    neg_neg,symmetric_D,neg_mul,neg_add_cancel] at a
  exact a

theorem Carried.norm_sq (hu : Carried X u) :
    HasDerivAt (fun t => ‖u t‖ ^ 2) 0 0 := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hu.pair hu)
  have e (p : Space) : (⟪p,p⟫_ℂ).re = ‖p‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) p).symm
  simpa only [Function.comp_def,Complex.reCLM_apply,e,Complex.zero_re] using d

theorem Carried.born (hu : Carried X u) (hv : Carried X v)
    (gu : ∀ t, u t ≠ 0) (gv : v 0 ≠ 0) :
    HasDerivAt (fun t => probability (u t) (v t)) 0 0 := by
  have e := (hu.pair hv).norm_sq
  have d := e.div (hu.norm_sq.mul hv.norm_sq)
    (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (gu 0)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr gv)))
  simp only [inner_zero_right,mul_zero,zero_mul,zero_add,sub_zero,zero_div] at d
  simp only [probability_formula (gu _)]
  exact d

/-- The measured probability has zero Lie variation for every spatial
field when test, reference and reading transform as half-densities. -/
theorem readings_covariant (X : Vec R) (m c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀)
    (h : Positive σ) (f : R) (z : ℂ) :
    HasDerivAt (fun t : ℝ => readings m c (σ₀ + t • transport X σ₀)
      (σ + t • transport X σ) (f + t • transport X f) z) 0 0 :=
  (probe_carried X z f).born (packet_carried X m c h₀ h)
    (fun _ => probe_ne _ _) (packet_ne _ _ _ _)

#print axioms probe_carried
#print axioms packet_carried
#print axioms Carried.born
#print axioms readings_covariant
end Readout
end ADM.Quantum.HalfFock.Oscillator.Profile
