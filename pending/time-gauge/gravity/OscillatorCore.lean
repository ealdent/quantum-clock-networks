import OscillatorGrade
import HalfVarianceMoment

/-! # Symmetric canonical fields and positive vacuum generator on HalfFock.P -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open Axis

def amp (m : ℝ) := Real.sqrt (floorVariance m)

theorem floor_pos {m : ℝ} (hm : 0 < m) : 0 < floorVariance m := by
  unfold floorVariance
  positivity

theorem amp_sq {m : ℝ} (hm : 0 < m) : amp m ^ 2 = floorVariance m :=
  Real.sq_sqrt (floor_pos hm).le

theorem scale_id {m : ℝ} (hm : 0 < m) : 2*m*amp m^2 = 1 := by
  rw [amp_sq hm,floorVariance]
  field_simp

theorem scale_idC {m : ℝ} (hm : 0 < m) : 2*(m:ℂ)*(amp m:ℂ)^2 = 1 := by
  exact_mod_cast scale_id hm

def position (m : ℝ) (f : R) : Module.End ℂ P :=
  (amp m:ℂ) • (rise f + d f)

def momentum (m : ℝ) (f : R) : Module.End ℂ P :=
  (Complex.I*m*amp m) • (rise f - d f)

def generator (m : ℝ) (L : R) : Module.End ℂ P :=
  (m:ℂ) • number L

theorem position_apply (m : ℝ) (f : R) (p : P) :
    position m f p = (amp m:ℂ) • (field f*p) := by
  rw [position,LinearMap.smul_apply,LinearMap.add_apply,rise_apply,sub_add_cancel]

theorem momentum_apply (m : ℝ) (f : R) (p : P) :
    momentum m f p = (Complex.I*m*amp m) • (field f*p - (2:ℂ) • d f p) := by
  rw [momentum,LinearMap.smul_apply,LinearMap.sub_apply,rise_apply]
  module

theorem position_symmetric (m : ℝ) (f : R) (p q : P) :
    ⟪embed (position m f p),embed q⟫_ℂ = ⟪embed p,embed (position m f q)⟫_ℂ := by
  rw [embed_inner,embed_inner,position_apply,position_apply,map_smulₛₗ form,
    LinearMap.smul_apply,map_smul,Complex.conj_ofReal,form_field]

theorem momentum_symmetric (m : ℝ) (f : R) (p q : P) :
    ⟪embed (momentum m f p),embed q⟫_ℂ = ⟪embed p,embed (momentum m f q)⟫_ℂ := by
  rw [embed_inner,embed_inner]
  simp only [momentum,LinearMap.smul_apply,LinearMap.sub_apply,
    map_smulₛₗ form,map_smul,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,
    rise_form,rise_swap]
  module

theorem ccr {m : ℝ} (hm : 0 < m) (f g : R) (p : P) :
    position m f (momentum m g p) - momentum m g (position m f p) =
    (Complex.I * B f g) • p := by
  simp only [position_apply,momentum_apply,d_step,map_smul,mul_smul_comm,mul_sub]
  rw [mul_left_comm (field f)]
  calc
    _ = (Complex.I * B f g * (2*(m:ℂ)*(amp m:ℂ)^2)) • p := by module
    _ = _ := by rw [scale_idC hm,mul_one]

theorem pp (m : ℝ) (f g : R) (p : P) :
    momentum m f (momentum m g p) = momentum m g (momentum m f p) := by
  simp only [momentum_apply,map_smul,map_sub,d_step,
    B_symm g f,commute_d f g]
  rw [mul_left_comm (field f)]
  module

theorem qq (m : ℝ) (f g : R) (p : P) :
    position m f (position m g p) = position m g (position m f p) := by
  simp only [position_apply,mul_smul_comm,mul_left_comm (field f)]

theorem generator_symmetric (m : ℝ) (L : R) (p q : P) :
    ⟪embed (generator m L p),embed q⟫_ℂ = ⟪embed p,embed (generator m L q)⟫_ℂ := by
  rw [embed_inner,embed_inner,generator,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smulₛₗ form,LinearMap.smul_apply,map_smul,Complex.conj_ofReal,number_symmetric]

theorem generator_position (m : ℝ) (L f : R) (p : P) :
    generator m L (position m f p) - position m f (generator m L p) =
      (-Complex.I) • momentum m (L*f) p := by
  simp only [generator,position,momentum,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,map_smul,map_add,number_rise,number_down]
  rw [smul_smul (-Complex.I),←mul_assoc,←mul_assoc,neg_mul,Complex.I_mul_I]
  module

theorem generator_momentum (m : ℝ) (L f : R) (p : P) :
    generator m L (momentum m f p) - momentum m f (generator m L p) =
      (Complex.I*(m^2:ℝ)) • position m (L*f) p := by
  simp only [generator,position,momentum,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,map_smul,map_sub,number_rise,number_down,Complex.ofReal_pow]
  module

theorem generator_positive {m : ℝ} (hm : 0 < m) (p : P) :
    0 ≤ (⟪embed p,embed (generator m 1 p)⟫_ℂ).re := by
  rw [embed_inner,generator,LinearMap.smul_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_nonneg hm.le (number_positive _)

theorem generator_vacuum (m : ℝ) (L : R) : generator m L 1 = 0 := by
  rw [generator,LinearMap.smul_apply,number_one,smul_zero]

def unitPair {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1) : Pair P Space where
  J := embed
  Ω := 1
  X := position m f
  Y := momentum m f
  unit := embed_one
  symX := position_symmetric _ _
  symY := momentum_symmetric _ _
  ccr := by rw [ccr hm,hf,mul_one]

theorem implements {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1) :
    (unitPair hm hf).Implements (m^2) (generator m 1) where
  vacuum := generator_vacuum _ _
  symmetric := generator_symmetric _ _
  position := by simpa only [one_mul] using generator_position m 1 f 1
  momentum := by simpa only [one_mul] using generator_momentum m 1 f 1

theorem ground {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1) :
    ‖(unitPair hm hf).q‖^2 = floorVariance m ∧
    lower m (unitPair hm hf).q (unitPair hm hf).p = 0 :=
  (implements hm hf).ground (generator_positive hm) hm rfl

theorem scaled_position (m : ℝ) (f : R) (p : P) :
    position m f (Variance.rescale (amp m) p) = Variance.rescale (amp m) (field f*p) := by
  rw [position_apply,map_mul,Variance.rescale_field,smul_mul_assoc]

/-- In the unscaled coordinate polynomial, the Gaussian drift is exactly m Q. -/
theorem scaled_momentum {m : ℝ} (hm : 0 < m) (f : R) (p : P) :
    momentum m f (Variance.rescale (amp m) p) =
      Variance.rescale (amp m) ((-Complex.I) • (d f p - (m:ℂ) • (field f*p))) := by
  rw [momentum_apply,Variance.d_rescale,map_smul,map_sub,map_smul,map_mul,
    Variance.rescale_field,smul_mul_assoc]
  calc
    _ = (-Complex.I) • ((2*(m:ℂ)*(amp m:ℂ)^2) • Variance.rescale (amp m) (d f p) -
        (m:ℂ) • ((amp m:ℂ) • (field f * Variance.rescale (amp m) p))) := by module
    _ = _ := by rw [scale_idC hm,one_smul]

theorem old_moments (m : ℝ) (p : P) :
    ⟪embed 1,embed (Variance.rescale (amp m) p)⟫_ℂ = Variance.moment (amp m) p := by
  rw [embed_inner,form_apply,show adj 1 = 1 by change lit (conj 1) = lit 1; rw [map_one],one_mul]
  rfl

#print axioms ccr
#print axioms pp
#print axioms generator_position
#print axioms generator_momentum
#print axioms generator_positive
#print axioms ground
#print axioms scaled_momentum
#print axioms old_moments
end ADM.Quantum.HalfFock.Oscillator
