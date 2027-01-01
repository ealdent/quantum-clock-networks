import SliceMultiVacuum

/-! # Candidate initial normal speed and recovery of the kick magnitude -/
noncomputable section
namespace ADM.Slice.LaunchRate
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Homogeneous (datum datum_eq Pure)
open Quantum.Motion (Launch)
open TorusSpace (R eval)
open Real (exp)
open scoped Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ : ℝ} {j j₁ j₂ : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

/-- Unsigned normal rate in the initial log-scale coordinate. -/
def rate (s c p : ℝ) : ℝ := Real.sqrt (c^2/16 + exp (-(6*s))*p^2/6)

theorem rate_sq (s c p : ℝ) : rate s c p ^ 2 = c^2/16 + exp (-(6*s))*p^2/6 :=
  Real.sq_sqrt (by positivity)

theorem rate_pos (s : ℝ) (hc : c ≠ 0) (p : ℝ) : 0 < rate s c p :=
  Real.sqrt_pos.mpr (by positivity)

theorem rate_strict (s c : ℝ) (h : |p₁| < |p₂|) : rate s c p₁ < rate s c p₂ := by
  have he : p₁^2 < p₂^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ h (abs_nonneg p₁) (by decide : 2 ≠ 0)
  apply Real.sqrt_lt_sqrt (by positivity)
  exact add_lt_add_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left he
    (Real.exp_pos _)) (by norm_num : 0 < (6:ℝ))) _

theorem rate_ne (s c : ℝ) (h : |p₁| ≠ |p₂|) : rate s c p₁ ≠ rate s c p₂ := by
  rcases lt_or_gt_of_ne h with ht | ht
  · exact (rate_strict s c ht).ne
  · exact (rate_strict s c ht).ne'

theorem rate_eq_iff (s c : ℝ) : rate s c p₁ = rate s c p₂ ↔ |p₁| = |p₂| := by
  refine ⟨fun h => by_contra (fun hn => rate_ne s c hn h), fun h => ?_⟩
  have he : p₁^2 = p₂^2 := by rw [← sq_abs p₁,h,sq_abs]
  rw [rate,rate,he]

#print axioms rate_sq
#print axioms rate_pos
#print axioms rate_strict
#print axioms rate_ne
#print axioms rate_eq_iff
end ADM.Slice.LaunchRate
