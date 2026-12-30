import ExpandingPhysical

/-! # Projectors and probabilities that respect both conditional constraints -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (embed P Space)
open HalfFock.Oscillator.Profile.Readout (projector projector_apply probability probability_formula)
open scoped InnerProductSpace ComplexConjugate
namespace Moving

variable {m c : ℝ} {z : Q} {F G : Family} {v : Fields J} {A : Module.End ℂ P}

theorem Solves.norm_sq (h : Solves m c z F) (k : Direction m c z v A) :
    HasDerivAt (fun t => ‖embed (F (line z v t))‖ ^ 2) 0 0 := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h.inner h k)
  have e (p : Space) : (⟪p,p⟫_ℂ).re = ‖p‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) p).symm
  simpa only [Function.comp_def,Complex.reCLM_apply,e,Complex.zero_re] using d

theorem Solves.inv_norm (h : Solves m c z F) (e : embed (F z) ≠ 0) :
    Invariant m c z (fun y => (‖embed (F y)‖:ℂ)⁻¹) := by
  intro u B k
  have hn := norm_ne_zero_iff.mpr e
  have a := (h.norm_sq k).sqrt (by rw [start]; exact pow_ne_zero _ hn)
  simp only [Real.sqrt_sq (norm_nonneg _),zero_div] at a
  have b := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 a
  simp only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_zero] at b
  have d := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).div b (by rw [start]; exact Complex.ofReal_ne_zero.mpr hn)
  simp only [mul_zero,sub_zero,zero_mul,zero_div] at d
  simp only [←one_div]
  exact d

def unit (F : Family) : Family := fun y => (‖embed (F y)‖:ℂ)⁻¹ • F y

theorem Solves.unit (h : Solves m c z F) (e : embed (F z) ≠ 0) :
    Solves m c z (Moving.unit F) := h.scale (h.inv_norm e)

theorem unit_norm (e : embed (F z) ≠ 0) : ‖embed (unit F z)‖ = 1 := by
  rw [unit,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]

def select (F G : Family) : Family := fun y =>
  (⟪embed (F y),embed (G y)⟫_ℂ / ⟪embed (F y),embed (F y)⟫_ℂ) • F y

theorem select_at (F G : Family) (y : Q) :
    embed (select F G y) = projector (embed (F y)) (embed (G y)) := by
  rw [select,map_smul,projector_apply,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal]

theorem Solves.select (h : Solves m c z F) (k : Solves m c z G) (e : embed (F z) ≠ 0) :
    Solves m c z (Moving.select F G) := by
  apply h.scale
  intro u B r
  have a := (h.inner k r).div (h.inner h r) (by rw [start]; exact inner_self_ne_zero.mpr e)
  simpa only [zero_mul,mul_zero,sub_zero,zero_div] using a

theorem Solves.born (h : Solves m c z F) (k : Solves m c z G) (e : embed (F z) ≠ 0)
    (g : embed (G z) ≠ 0) (r : Direction m c z v A) :
    HasDerivAt (fun t => probability (embed (F (line z v t))) (embed (G (line z v t)))) 0 0 := by
  have a := ((h.select k e).norm_sq r).div (k.norm_sq r)
    (by rw [start]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr g))
  simpa only [select_at,probability,zero_mul,mul_zero,sub_zero,zero_div] using a

#print axioms Solves.norm_sq
#print axioms Solves.unit
#print axioms unit_norm
#print axioms select_at
#print axioms Solves.select
#print axioms Solves.born
end Moving

end ADM.Quantum.Response
