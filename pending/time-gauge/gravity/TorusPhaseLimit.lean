import TorusPhaseWeight
import TorusPhaseEstimate

/-! # Whole-chart localization suppresses all bounded operators at fixed Planck constant -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

open TorusAtlas (includeFinite Ball)

theorem amount_zero (t d : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun S : Finset Site => B^S.card * amount S t d) atTop (𝓝 0) := by
  have hi : Tendsto (fun i => B * siteFactor t d i) cofinite (𝓝 0) := by
    simpa only [siteFactor,mul_zero,zero_div,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true]
      using (((((site_limit.const_mul t).pow 2).const_mul 2).div_const (π*d^2)).pow 2).const_mul B
  have he := (product_limit (fun i => mul_nonneg hB (sq_nonneg _)) hi).const_mul
    ((2*t^2/(π*d^2))^5)
  rw [mul_zero] at he
  refine he.congr fun S => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,amount]
  unfold siteFactor
  ring

theorem collapse {t d B C : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (b : Finset Site → ScaleTT.Frame) (hd : ∀ S, (b S).unit = d)
    (ρ : Finset Site → Width) (r : Finset Site → ℝ)
    (f : ∀ S, (Mode S → ℂ) → ℝ) (hf : ∀ S, Measurable (f S))
    (hC : ∀ S z, |f S z| ≤ C * B^S.card)
    (hs : ∀ S z, f S z ≠ 0 →
      Ball s t (includeFinite S (decode (b S) (ρ S) S (r S,z)))) :
    Tendsto (fun S => ‖operator (f S) (hf S) (hC S)‖) atTop (𝓝 0) := by
  have h := (amount_zero t d hB).const_mul C
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) fun S => ?_
  rw [← mul_assoc,← hd S]
  exact chart_estimate _ _ ht (f S) (hf S) (hC S) (hs S)

#print axioms amount_zero
#print axioms collapse

end ADM.Quantum.TorusPhase
