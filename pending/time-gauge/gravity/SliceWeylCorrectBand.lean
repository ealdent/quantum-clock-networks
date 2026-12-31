import SliceWeylCorrectFlow

/-! # Uniform accuracy through arbitrary polynomial durations at linear energy cost on each band. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

/-- Order n+k gives error o(R⁻ᵏ) uniformly up to time Rⁿ. -/
theorem polynomial_time (n k : ℕ) (A : Finset Occ) {b : ℝ} (hb : 0 < b) :
    let G := scheme (n+k) (alphabet A)
    let E := adjusted (n+k) (alphabet A)
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ (R:ℝ)^n → ∀ v, supported A v →
      (R:ℝ)^k * ‖flow t (G.seat R v) - Escape.tone (E.fee R) t • G.seat R (flow t v)‖ ≤
        b * ‖v‖ := by
  dsimp only
  filter_upwards [eventually_entry (n+k) A hb,eventually_gt_atTop 0] with R hr hp t ht v hv
  have hk : 0 < (R:ℝ)^k := by positivity
  apply (le_div_iff₀' hk).mp
  rw [mul_div_right_comm]
  refine dynamics_le _ (div_pos hb hk).le ?_
  intro μ hμ
  apply (le_div_iff₀ hk).mpr
  have h := hr μ (hv μ hμ)
  rw [pow_add,mul_right_comm] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) hk.le) h.le

def band (B : ℝ) := (Low.finite B).toFinset

theorem band_iff {B : ℝ} {v : Space} : supported (band B) v ↔
    ∀ μ, incl v μ ≠ 0 → total μ ≤ B := by
  simp only [supported,band,Set.Finite.mem_toFinset,Low.allowed,Set.mem_setOf_eq]
  constructor
  · exact fun h μ hμ => (h μ hμ).2
  · exact fun h μ hμ => ⟨fun hz => hμ (v.property μ hz),h μ hμ⟩

theorem linear_cost (m : ℕ) (B : ℝ) :
    let G := scheme m (alphabet (band B))
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ v, supported (band B) v →
      supported (band (C * R)) (G.seat R v) := by
  let A := band B
  let G := scheme m (alphabet A)
  let E := adjusted m (alphabet A)
  obtain ⟨C,hC,hC'⟩ := basePad_bound m (alphabet A)
  have small : ∀ᶠ R : ℕ in atTop, ∀ μ ∈ A, Lift.relative E R μ < total μ + 1 := by
    refine (eventually_all_finset A).mpr fun μ _ =>
      (G.limit μ).eventually (gt_mem_nhds (by linarith : total μ < total μ + 1))
  refine ⟨C+7+|B|,by positivity,?_⟩
  filter_upwards [small,eventually_ge_atTop 1] with R hr hp v hv
  apply band_iff.mpr
  intro ν hν
  have hm : ν ∈ range (E R) := by
    by_contra hx
    exact hν (G.seat_zero R v hx)
  obtain ⟨μ,rfl⟩ := hm
  have hx : incl v μ ≠ 0 := by rw [← G.seat_coeff R]; exact hν
  have ht := hr μ (hv μ hx)
  change total (E R μ) - (6 * (R:ℝ) + basePad m R (alphabet A)) < total μ + 1 at ht
  have hp' : 1 ≤ (R:ℝ) := by exact_mod_cast hp
  nlinarith [hC' R hp,band_iff.mp hv μ hx,le_abs_self B,abs_nonneg B]

#print axioms polynomial_time
#print axioms band_iff
#print axioms linear_cost

end Tidal.Fock.Reserve

end ADM.Slice
