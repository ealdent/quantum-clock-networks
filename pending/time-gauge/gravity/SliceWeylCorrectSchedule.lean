import SliceWeylCorrectPlan

/-! # One encoding sequence recovers every fixed band through all polynomial horizons. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve.Diagonal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

theorem apply_diagonal (f : ℕ → Lift.Scheme) (R : ℕ) (μ : Occ) :
    diagonal f R μ = f R R μ := rfl

set_option maxHeartbeats 360000

def budget (R : ℕ) : ℝ := (R:ℝ)^2

theorem band_selected (B : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ μ ∈ band B, μ ∈ sample (stage R) := by
  have ht : Tendsto (fun R => (stage R:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp growing
  filter_upwards [ht.eventually (eventually_ge_atTop B)] with R hr μ hμ
  apply Finset.mem_union_left
  rw [band,Set.Finite.mem_toFinset] at hμ ⊢
  exact ⟨hμ.1,hμ.2.trans hr⟩

theorem cost (B : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ v, supported (band B) v →
      supported (band (budget R)) (reference.seat R v) := by
  filter_upwards [selected,band_selected B] with R hR hs v hv
  apply band_iff.mpr
  intro ν hν
  have hm : ν ∈ range (program R) := by
    by_contra hx
    exact hν (reference.seat_zero R v hx)
  obtain ⟨μ,rfl⟩ := hm
  have hx : incl v μ ≠ 0 := by rw [← reference.seat_coeff R]; exact hν
  rw [program,apply_diagonal]
  exact (hR μ (hs μ (hv μ hx))).1

theorem accuracy (B : ℝ) (n k : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ (budget R)^n → ∀ v, supported (band B) v →
      ‖flow t (reference.seat R v) - Escape.tone (program.fee R) t •
        reference.seat R (flow t v)‖ ≤ (1 / (budget R)^k) * ‖v‖ := by
  filter_upwards [selected,band_selected B,growing.eventually (eventually_ge_atTop (n+k)),
    eventually_ge_atTop 1] with R hR hs hj hp t ht v hv
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hp
  have hb : 0 < budget R := pow_pos (by linarith : (0:ℝ) < R) _
  refine dynamics_le reference (by positivity) ?_
  intro μ hμ
  apply (le_div_iff₀' (pow_pos hb k)).mpr
  rw [← mul_assoc,relative_eq]
  have he : (budget R)^k * |t| ≤ (R:ℝ)^(4*stage R) := by
    apply le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg hb.le k))
    rw [← pow_add,budget,← pow_mul]
    exact pow_le_pow_right₀ h1 (by omega)
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
    (hR μ (hs μ (hv μ hμ))).2

#print axioms apply_diagonal
#print axioms band_selected
#print axioms cost
#print axioms accuracy

end Tidal.Fock.Reserve.Diagonal

end ADM.Slice
