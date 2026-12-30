import TorusSharpDiagonal
import TorusSharpBound
import TorusSharpSeat

/-! # The actual physical vacuum law of a bounded shear coordinate -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open NormalField ShearLift
open AntiWick.Infinite Osgood
open scoped NNReal

variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {j : D →ₗ[ℂ] ↥neutral} {U P : Op D} {x : D} {i : Fin 5}
  {h k M : ℝ} {A : Detector}

def level (a M : ℝ) (f : ℝ → ℝ) (t : ℝ) := (smear f t + a)/M

variable (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (a M : ℝ)

def powerWave (n : ℕ) :=
  (normalize a M (quant hf hC).toLinearMap ^ n) (vector 0)

theorem powerWave_succ (n : ℕ) :
    powerWave hf hC a M (n+1) =
      (M:ℂ)⁻¹ • (quant hf hC (powerWave hf hC a M n) + (a:ℂ) • powerWave hf hC a M n) := by
  rw [powerWave,pow_succ',Module.End.mul_apply]
  rfl

theorem wave_step (v : Fock Unit) :
    ⇑(transform ((M:ℂ)⁻¹ • (quant hf hC v + (a:ℂ) • v))) =ᵐ[volume]
      fun t => (level a M f t : ℂ) * transform v t := by
  rw [map_smul,map_add,map_smul]
  filter_upwards [Lp.coeFn_smul (M:ℂ)⁻¹
    (transform (quant hf hC v) + (a:ℂ) • transform v),
    Lp.coeFn_add (transform (quant hf hC v)) ((a:ℂ) • transform v),
    Lp.coeFn_smul (a:ℂ) (transform v),transform_quant_ae hf hC v] with t he he' hu hv
  simp only [he,Pi.smul_apply,smul_eq_mul,he',Pi.add_apply,hu,hv,level]
  rw [Complex.ofReal_div,Complex.ofReal_add,div_eq_mul_inv]
  ring

theorem transform_powerWave (n : ℕ) :
    ⇑(transform (powerWave hf hC a M n)) =ᵐ[volume]
      fun t => ((level a M f t : ℂ) ^ n) * (gauss t : ℂ) := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul]
    exact transform_vacuum
  | succ n ih =>
    rw [powerWave_succ]
    refine (wave_step hf hC a M _).trans ?_
    filter_upwards [ih] with t ht
    rw [ht,pow_succ',mul_assoc]

theorem powerWave_moment (n : ℕ) :
    ⟪vector 0, powerWave hf hC a M n⟫_ℂ =
      ((∫ t, level a M f t ^ n * gauss t ^ 2 : ℝ) : ℂ) := by
  rw [← transform.inner_map_map,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [transform_vacuum,transform_powerWave hf hC a M n] with t hv hp
  rw [hv,hp,RCLike.inner_apply']
  push_cast
  rw [Complex.conj_ofReal]
  ring

variable (hA : ∀ z, A.value z = f (z (.inl i)).re)
  (hx : j x = vacuum) (hu : ∀ y, j (U y) = A.act (j y))
include hA hx hu

theorem lift_power (n : ℕ) :
    j (((normalize a M U)^n) x) = seat i (powerWave hf hC a M n) := by
  induction n with
  | zero =>
    change j x = seat i (vector 0)
    rw [hx,seat_vacuum]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,powerWave_succ]
    simp only [normalize,LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,
      map_smul,map_add,hu] at ih ⊢
    rw [ih,seat_act i hf hC A hA]
    rfl

include hf hC in
/-- Powers of the actual compressed operator. No interchange between a power
and the coherent-state integral is used. -/
theorem physical_moment (n : ℕ) :
    ⟪j x,j (((normalize a M U)^n) x)⟫_ℂ =
      ((∫ t, level a M f t ^ n * gauss t ^ 2 : ℝ) : ℂ) := by
  rw [lift_power hf hC a M hA hx hu,hx,← seat_vacuum i,(seat i).inner_map_map,powerWave_moment]
#print axioms powerWave_succ
#print axioms wave_step
#print axioms transform_powerWave
#print axioms powerWave_moment
#print axioms lift_power
#print axioms physical_moment

end ADM.Quantum.Sharp
