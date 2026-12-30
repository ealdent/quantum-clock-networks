import TorusShearVacForm

/-! # Combined powers of energy and particle number, with exponential penalty -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

variable (hc : c ≠ 0)

open TorusQuantum (model chartAt momentum momentum_zero momentum_hom)
open ScaleQuantum (ket probability)
variable (S : Finset Site) (r : ℝ)

open TorusForm (Block vac neutral_mem energy column H_hermitian sq read mass aligned_unit
  after_diagonal expectation intensity)

/-- Free wave energy, an independent number weight and even an exponential
particle penalty can be imposed together. All powers are on the squared norm. -/
def combined (p q A : ℝ) (N : ℕ) (i : Block S N) : ℝ :=
  ((i.val.card:ℝ)+1)^p * energy i.val ^ q * (A^i.val.card)^2

theorem combined_controlled (p q : ℝ) {A : ℝ} (hA : 0 < A) :
    Controlled S (combined S p q A) where
  pos N i := by
    have hE := zero_lt_one.trans_le (TorusForm.energy_ge i.val)
    unfold combined
    positivity
  vacuum N := by simp [combined,vac,TorusForm.energy_zero]
  bound := by
    let d : ℝ := p * (1/2)
    refine ⟨1,2^(max 0 d) * A,zero_lt_one,by positivity,fun n N h => ?_⟩
    change Real.sqrt (((((particles S n).card:ℝ)+1)^p * energy (particles S n) ^ q) *
      (A^(particles S n).card)^2) ≤ _
    rw [energy_level,particles_card,Real.one_rpow,mul_one,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      one_mul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
      exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (max 0 d),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by simp) (le_max_right _ _)).trans
      (Real.rpow_le_rpow (by positivity) hn (le_max_left _ _))

theorem no_relative_bound (p q : ℝ) {A : ℝ} (hA : 0 < A)
    (offset : ∀ N : ℕ, (Block S N → ℝ) → ℝ) :
    ¬ ∃ K : ℝ, ∀ (N : ℕ) (y : Block S N → ℂ),
      |expectation (TorusForm.H b ρ hc r S N) y - offset N (intensity y)| ≤
        K * sq (combined S p q A N) y := by
  rintro ⟨K,hK⟩
  obtain ⟨N,hN⟩ := (form_escape b ρ hc S r _ (combined_controlled S p q hA) K).exists
  obtain ⟨y,hy,he⟩ := hN (offset N)
  have hh := hK N y
  rw [hy,mul_one] at hh
  exact he.not_ge hh

#print axioms combined_controlled
#print axioms no_relative_bound

end ADM.Quantum.TorusShearVac
