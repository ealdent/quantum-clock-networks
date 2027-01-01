import TorusShellThreshold

/-! # The double-logarithm margin for tracking at bounded widths -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def margin (h n : ℝ) := Real.log (1/h)/2 - n - Real.log (Real.log (2+n))/2

theorem margin_eq {h n : ℝ} (hh : 0 < h) (hn : 0 ≤ n) :
    ratio h n = Real.exp (2 * margin h n) := by
  have hl : 0 < Real.log (2+n) := Real.log_pos (by linarith)
  rw [show 2 * margin h n =
      (-2*n + Real.log (1/h)) - Real.log (Real.log (2+n)) by unfold margin; ring,
    Real.exp_sub,Real.exp_add,Real.exp_log (by positivity),Real.exp_log hl,ratio]
  ring

theorem margin_iff {n : ℝ → ℝ} (hn : Tendsto n (𝓝[>] 0) atTop) :
    Tendsto (fun h => ratio h (n h)) (𝓝[>] 0) atTop ↔
    Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop := by
  constructor
  · intro hr
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [self_mem_nhdsWithin,hn.eventually (eventually_ge_atTop 0),
      hr.eventually (eventually_ge_atTop (Real.exp (2*A)))] with h hh hh' ht
    rw [margin_eq hh hh',Real.exp_le_exp] at ht
    linarith
  intro hm
  have he := Real.tendsto_exp_atTop.comp (hm.const_mul_atTop zero_lt_two)
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hn.eventually (eventually_ge_atTop 0)]
    with h hh h0 using (margin_eq hh h0).symm

theorem Criterion.margin_needed {n : ℝ → ℝ} {B : ℝ → ScaleTT.Frame}
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hj : Criterion B (fun h => cutoff (n h))) :
    Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop :=
  (margin_iff hn).mp (critical_ratio hn hj)

theorem criterion_iff_margin {n : ℝ → ℝ} {B : ℝ → ScaleTT.Frame} {K : ℝ}
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hK : ∀ᶠ h in 𝓝[>] 0, ∀ i ∈ cutoff (n h), gain (B h) i ≤ K) :
    Criterion B (fun h => cutoff (n h)) ↔
      Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop :=
  ⟨Criterion.margin_needed hn,fun h => ratio_suffices hn hK ((margin_iff hn).mpr h)⟩

#print axioms criterion_iff_margin

end ADM.Quantum.AntiWick.Infinite.Shell
