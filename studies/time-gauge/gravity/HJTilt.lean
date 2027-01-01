import HJProducts

/-! # Exact finite commutator shift by the volume phase

The cosmological multiplier cancels against the second commutator
when 3 c² / 8 = 2 Λ. This statement is algebraic on polynomial waves.
It does not require the exponential of the volume multiplier to act
on that domain.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 820000

private theorem energy_split {A : Type} [CommRing A] [Algebra ℝ A]
    {C : Chart A} (m : Metric C) (s : State A) (Λ : ℝ) :
    m.energy s (minimal Λ) = m.energy s (minimal 0) + (2*Λ) • m.v := by
  simp only [Metric.energy, Metric.kinetic, minimal, constR, Algebra.smul_def,
    map_mul, map_zero, map_ofNat]
  ring

variable (Λ c : ℝ) (N : R) (a b d : L)

theorem potential_split :
    (normal (Interaction.const 0) Λ N).U =
      (normal (Interaction.const 0) 0 N).U + (2*Λ) • smearedVolume N := by
  simp only [normal, Region.normal_U, potentialDensity, smearedVolume]
  rw [energy_split metric _ Λ, mul_add, Algebra.smul_def (2*Λ), Algebra.smul_def (2*Λ)]
  ring

theorem H_base (u : Interaction) :
    H u Λ N = gravK N + mult (normal u Λ N).U := by
  apply LinearMap.ext
  intro ψ
  obtain ⟨p,q,rfl⟩ := Domain.cases _ ψ
  apply Subtype.ext
  funext z
  rw [H, gravK, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    Calculus.H_wave, Calculus.H_wave, mult_apply]
  have same : (region.normal (kernel N) 0).N = (normal u Λ N).N := rfl
  simp only [Domain.wave, Domain.amp, Poly.ev_H, same,
    show (region.normal (kernel N) 0).U = 0 from rfl, value_zero, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_zero]
  ring

theorem H_decompose :
    H (Interaction.const 0) Λ N =
      gravK N + mult (normal (Interaction.const 0) 0 N).U +
      (2*(Λ:ℂ)) • mult (smearedVolume N) := by
  have cast (r : ℝ) (A : Module.End ℂ Wave) : r • A = (r:ℂ) • A := by
    rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul, mul_one], smul_one_smul]
  rw [H_base, potential_split, mult_add, mult_smul, cast, Complex.ofReal_mul,
    Complex.ofReal_ofNat, add_assoc]

theorem H_br :
    br (H (Interaction.const 0) Λ N) (mult a) = br (gravK N) (mult a) := by
  rw [H_base, br, br, add_mul, mul_add, mult_comm]
  abel

theorem H_third :
    br (br (br (H (Interaction.const 0) Λ N) (mult a)) (mult b)) (mult d) = 0 := by
  rw [H_br, gravK_third]

theorem mult_volume_pair :
    mult ((normal (Interaction.const 0) 0 N).N metric.v metric.v) =
      (-3/8:ℂ) • mult (smearedVolume N) := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext z
  have h : region.calculus.value z ((normal (Interaction.const 0) 0 N).N metric.v metric.v) =
      (-3/8:ℝ) * region.calculus.value z (smearedVolume N) := by
    simpa only [smeared_one, mul_one] using
      gamma_volume (potentialDensity (Interaction.const 0) 0 N) N 1 1 z
  rw [LinearMap.smul_apply, mult_apply, h]
  change _ = (-3/8:ℂ) * (mult (smearedVolume N) ψ).val z
  rw [mult_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_ofNat, mul_assoc]

theorem H_double_volume :
    br (br (H (Interaction.const 0) Λ N) (mult metric.v)) (mult metric.v) =
      (3/4:ℂ) • mult (smearedVolume N) := by
  rw [H_br, gravK_double, mult_volume_pair, smul_smul, show (-2:ℂ)*(-3/8) = 3/4 by ring]

private theorem phase_coeff (h : 3*c^2/8 = 2*Λ) :
    ((Complex.I*(c:ℂ))^2 / 2) * (3/4) = -(2*(Λ:ℂ)) := by
  have e : (3:ℂ)*(c:ℂ)^2/8 = 2*(Λ:ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal h
  rw [mul_pow, Complex.I_sq, ← e]
  ring

/-- The finite BCH polynomial for right commutation with i c V. -/
theorem H_tilt (h : 3*c^2/8 = 2*Λ) :
    H (Interaction.const 0) Λ N +
      (Complex.I*(c:ℂ)) • br (H (Interaction.const 0) Λ N) (mult metric.v) +
      ((Complex.I*(c:ℂ))^2/2) •
        br (br (H (Interaction.const 0) Λ N) (mult metric.v)) (mult metric.v) =
    gravK N + (Complex.I*(c:ℂ)) • br (gravK N) (mult metric.v) +
      mult (normal (Interaction.const 0) 0 N).U := by
  rw [H_double_volume, H_br, H_decompose, smul_smul, phase_coeff Λ c h,
    show (-(2*(Λ:ℂ))) • mult (smearedVolume N) =
      -((2*(Λ:ℂ)) • mult (smearedVolume N)) from neg_smul (2*(Λ:ℂ)) (mult (smearedVolume N))]
  abel

/-- At order zero in the gradient potential the constant wave solves
the tilted equation for every lapse. -/
theorem tilted_seed :
    (gravK N + (Complex.I*(c:ℂ)) • br (gravK N) (mult metric.v)) seed = 0 := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, gravK_mul, gravK_seed, smul_zero, add_zero]

/-- The total volume phase leaves the spatial generator unchanged. -/
theorem D_volume_mult (X : Vec R) : br (D X) (mult metric.v) = 0 := by
  have e : mult ((tangent X).S metric.v) = 0 := by
    apply LinearMap.ext
    intro ψ
    apply Subtype.ext
    funext z
    change (mult ((tangent X).S metric.v) ψ).val z = 0
    rw [mult_apply, ← smeared_one, tangent_volume, volume_value]
    simp only [Electric.Chart.dir, Derivation.map_one_eq_zero, mul_zero, Finset.sum_const_zero,
      zero_mul, map_zero, neg_zero, Complex.ofReal_zero]
  rw [D_mul, e, smul_zero]

#print axioms tilted_seed
#print axioms D_volume_mult
#print axioms potential_split
#print axioms H_base
#print axioms H_decompose
#print axioms H_br
#print axioms H_third
#print axioms mult_volume_pair
#print axioms H_double_volume
#print axioms H_tilt
end ADM.Quantum.HJ
