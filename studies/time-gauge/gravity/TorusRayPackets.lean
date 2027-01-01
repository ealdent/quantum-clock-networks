import TorusRayEvent
import TorusProjectionBound
import TorusGaussianTail

/-! # Polynomial projection cost and control of a distant ray -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
variable {S : Finset Site}
variable (z : Mode S → ℂ) (hz : ∀ i, ‖z i‖ = 1)

def penalty (S : Finset Site) (n : ℕ) : ℝ :=
  (4*((n:ℝ)+1))^(Fintype.card (Mode S))

def center (n : ℕ) := Real.sqrt (n:ℝ) • z

def source (n : ℕ) := insert S (coherent (center z n))

def packet (n : ℕ) := prepared (source z n)

theorem penalty_nonneg (S : Finset Site) (n : ℕ) : 0 ≤ penalty S n := by
  unfold penalty
  positivity

include hz in
theorem mass (n : ℕ) : 1 ≤ penalty S n * ‖onto (source z n)‖^2 := by
  obtain ⟨μ,hμ,h⟩ := coefficient_lower z hz n
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (entry_le (coherent (center z n)) μ hμ) _) (penalty_nonneg S n))

include hz in
theorem packet_unit (n : ℕ) : ‖packet z n‖ = 1 := prepared_unit _ (mass z hz n)

def tailSymbol (δ : ℝ) (n : ℕ) (y : Mode S → ℂ) : ℝ :=
  if δ * Real.sqrt (n:ℝ) ≤ ‖center z n - y‖ then 1 else 0

theorem tail_meas (δ : ℝ) (n : ℕ) : Measurable (tailSymbol z δ n) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.sub measurable_id).norm)
    measurable_const measurable_const

theorem tail_bound (δ : ℝ) (n : ℕ) (y : Mode S → ℂ) : |tailSymbol z δ n y| ≤ 1 := by
  unfold tailSymbol
  split <;> norm_num

private theorem root_tends : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr (fun a => ?_)
  filter_upwards [eventually_ge_atTop (Nat.ceil (a^2))] with n hn
  have he : a^2 ≤ (n:ℝ) := Nat.ceil_le.mp hn
  exact (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans (Real.sqrt_le_sqrt he))

theorem tail_dominates (f : (Mode S → ℂ) → ℝ) (L : ℝ)
    (hl : Tendsto (fun w : ℝ × (Mode S → ℂ) => f (w.1 • w.2)) (atTop ×ˢ 𝓝 z) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ y, miss ε L f y ≤ tailSymbol z δ n y := by
  have e : ∀ᶠ u in 𝓝 L, |u-L| < ε := Metric.ball_mem_nhds L hε
  obtain ⟨U,hU,V,hV,h⟩ := eventually_prod_iff.mp (hl.eventually e)
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hV
  refine ⟨δ,hδ,?_⟩
  filter_upwards [root_tends.eventually hU,root_tends.eventually (eventually_gt_atTop 0)]
    with n hn hn' y
  let r := Real.sqrt (n:ℝ)
  have hr : 0 < r := hn'
  change miss ε L f y ≤ if δ*r ≤ ‖r • z-y‖ then 1 else 0
  by_cases hfar : δ * r ≤ ‖r • z - y‖
  · rw [if_pos hfar]
    exact (le_abs_self _).trans (miss_bound _ _ _ _)
  have close : dist (r⁻¹ • y) z < δ := by
    rw [dist_comm,dist_eq_norm]
    have hu : r * ‖z - r⁻¹ • y‖ < δ * r := by
      nth_rw 1 [← Real.norm_of_nonneg hr.le]
      rw [← norm_smul,smul_sub,smul_inv_smul₀ hr.ne']
      exact lt_of_not_ge hfar
    rwa [mul_comm, mul_lt_mul_iff_left₀ hr] at hu
  have hv : |f (r • (r⁻¹ • y))-L| < ε := h hn (he close)
  rw [smul_inv_smul₀ hr.ne'] at hv
  rw [miss,if_neg (not_le.mpr hv),if_neg hfar]

#print axioms packet_unit
#print axioms tail_dominates
end ADM.Quantum.AntiWick.Infinite.Ray
