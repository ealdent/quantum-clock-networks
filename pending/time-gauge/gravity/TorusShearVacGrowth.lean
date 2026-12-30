import TorusShearVacFactorial

/-! # Finite radius and growth faster than every exponential envelope -/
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

def term (S : Finset Site) (r : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  amplitude b ρ hc S r n * z^n / (Real.sqrt (n.factorial:ℝ) : ℂ)

theorem outside (S : Finset Site) (r : ℝ) {z : ℂ} (hz : turn b ρ < ‖z‖) :
    ¬ Tendsto (term b ρ hc S r z) atTop (𝓝 0) := by
  intro hh
  have ht := turn_pos b ρ
  have hp := ht.trans hz
  have hg : ‖turn b ρ / ‖z‖‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (div_pos ht hp),div_lt_iff₀ hp,one_mul]
    exact hz
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 3 hg).tendsto_atTop_zero
  have h₂ := (h₁.mul hh.norm)
  rw [zero_mul] at h₂
  obtain ⟨n,hn,hb⟩ := ((factorial_growth b ρ hc S r 1).and_eventually
    (h₂.eventually_lt_const zero_lt_one)).exists
  have hf : 0 < Real.sqrt (n.factorial:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  change (n:ℝ)^3 * (turn b ρ / ‖z‖)^n * ‖term b ρ hc S r z n‖ < 1 at hb
  rw [term,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hf,
    div_pow] at hb
  have e : (n:ℝ)^3 * (turn b ρ ^ n / ‖z‖ ^ n) *
      (‖amplitude b ρ hc S r n‖ * ‖z‖ ^ n / Real.sqrt (n.factorial:ℝ)) =
      (n:ℝ)^3 * (‖amplitude b ρ hc S r n‖ * turn b ρ ^ n) / Real.sqrt (n.factorial:ℝ) := by
    field_simp
  rw [e,div_lt_iff₀ hf] at hb
  exact hn.not_ge hb.le

private theorem domination {t A : ℝ} (ht : 0 < t) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^3 * (A^n * t^n) < Real.sqrt (n.factorial:ℝ) := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop ((8*A*t)^2)
  filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
  have he : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_iff₀ hf,one_mul,← pow_mul,mul_comm 2 n,pow_mul] at hn
  apply lt_of_le_of_lt _ (Real.lt_sqrt_of_sq_lt hn)
  rw [mul_pow,mul_pow,show (8:ℝ) = 2^3 by norm_num,← pow_mul,mul_comm 3 n,pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem superexponential (S : Finset Site) (r B : ℝ) {A : ℝ} (ha : 0 < A) :
    ∃ᶠ n : ℕ in atTop, B * A^n < ‖amplitude b ρ hc S r n‖ := by
  have ht := turn_pos b ρ
  apply ((factorial_growth b ρ hc S r |B|).and_eventually (domination ht ha)).mono
  intro n h
  by_contra! hn
  have hb := hn.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg ha.le n))
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le n))
    (show 0 ≤ (n:ℝ)^3 by positivity)
  exact h.1.not_ge (e.trans (by
    rw [mul_assoc |B|,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)))

theorem powers (S : Finset Site) (r B p : ℝ) :
    ∃ᶠ n : ℕ in atTop, B * ((n:ℝ)+1)^p < ‖amplitude b ρ hc S r n‖ := by
  apply (superexponential b ρ hc S r |B| (A:=(2:ℝ)^(max 0 p)) (by positivity)).mono
  intro n h
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  apply lt_of_le_of_lt _ h
  refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (max 0 p),
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact (Real.rpow_le_rpow_of_exponent_le (by simp) (le_max_right _ _)).trans
    (Real.rpow_le_rpow (by positivity) hn (le_max_left _ _))

#print axioms outside
#print axioms superexponential
#print axioms powers

end ADM.Quantum.TorusShearVac
