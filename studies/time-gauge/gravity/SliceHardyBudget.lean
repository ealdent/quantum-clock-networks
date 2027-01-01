import SliceHardyBudgetLower

/-! # A duration-independent energy and bandwidth budget for all homogeneous launches -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
variable {δ T : ℝ}

/-- Exact conservation on the strong domain, including the standard deviation. -/
theorem orbit_budget (x : ↥(GroupLaw.domain flow)) (t : ℝ) :
    ∃ y : ↥(GroupLaw.domain flow), y.val = flow t x.val ∧
      energyMean y = energyMean x ∧ energySpread y = energySpread x := by
  obtain ⟨y,hy,he⟩ := group.invariant x t
  have hm : energyMean y = energyMean x := by
    rw [energyMean,hy,he,group.inner,energyMean]
  refine ⟨y,hy,hm,?_⟩
  rw [energySpread,hm,hy,he,← map_smul,← map_sub,← embed.norm_map,intertwine,
    LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,energySpread]

/-- The lower bound on the template spread uses one actual nonconstant
Einstein launch. It does not require a launch of every prescribed duration. -/
theorem template_spread (hδ : δ < 1) (ξ : ↥(GroupLaw.domain flow)) (hn : ‖ξ.val‖ = 1)
    (ht : ∀ (T : ℝ) (hT : 0 < T), Tracks δ T (resize hT ξ.val)) :
    (1-δ)/8 ≤ energySpread ξ := by
  obtain ⟨u,a,_,hw⟩ := Family.examples 0 (show (1:ℝ) ≠ 0 by norm_num)
  obtain ⟨p,T,ε,γ,q,ψ,hT,_⟩ := hw 0 1 zero_lt_one
  have h := (tracking_cost q (rescaled hT ξ) (((resize hT).norm_map ξ.val).trans hn)
    hδ (ht T hT)).2
  rwa [rescaled_spread,mul_div_cancel₀ _ hT.ne'] at h

/-- One finite template (including its energy moments) works at every
positive duration by dilation. The upper edge and the first two central
scales are independent of the chosen Einstein history. -/
theorem exact_budget (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ (N : ℕ) (ξ : ↥(GroupLaw.domain flow)),
      ‖ξ.val‖ = 1 ∧ InBand N ξ.val ∧
      energyMean ξ ∈ Ioo 1 (2*(N:ℝ)+1) ∧
      (1-δ)/8 ≤ energySpread ξ ∧ energySpread ξ < (N:ℝ) ∧
      (energySpread ξ)^2 < (energyMean ξ - 1) * (2*(N:ℝ)+1 - energyMean ξ) ∧
      ∀ (T : ℝ) (hT : 0 < T), let x := rescaled hT ξ
        ‖x.val‖ = 1 ∧ Tracks δ T x.val ∧
        (∀ τ : ℝ, Shift.Supported (Icc (1/T) ((2*(N:ℝ)+1)/T))
          (fourier (embed (flow τ x.val)))) ∧
        energyMean x = energyMean ξ / T ∧
        energySpread x = energySpread ξ / T ∧
        ‖energy flow x‖ ≤ (2*(N:ℝ)+1)/T := by
  obtain ⟨N,ξ,hn,hb,ht⟩ := budget_template hδ
  refine ⟨N,ξ,hn,hb,strict_band ξ hn hb,template_spread h1 ξ hn ht,?_,
    band_variance ξ hn hb,?_⟩
  · linarith only [band_spread ξ hn hb]
  intro T hT x
  have hnorm : ‖x.val‖ = 1 := ((resize hT).norm_map ξ.val).trans hn
  have hp : Shift.Supported (Icc (1/T) ((2*(N:ℝ)+1)/T)) (fourier (embed x.val)) :=
    resize_band hT hb
  refine ⟨hnorm,ht T hT,?_,rescaled_mean hT ξ,rescaled_spread ξ hT,?_⟩
  · intro τ
    filter_upwards [hp,fourier_flow τ x.val] with r hr he hr'
    rw [he,hr hr',mul_zero]
  exact (band_norm x (one_div_pos.mpr hT).le hp).trans_eq (by rw [hnorm,mul_one])

#print axioms orbit_budget
#print axioms template_spread
#print axioms exact_budget

end ADM.Slice.Hardy
