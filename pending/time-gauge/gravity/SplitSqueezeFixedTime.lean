import SplitSqueezeOrbit

/-! # No projective strong limit for almost every fixed nonzero pulse duration -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace ComplexConjugate
open LocalPulse

open Oscillation MeasureTheory SplitWick.Recovery
variable {J : ℕ → ℕ} {d r e : ℕ → ℝ}

/-- The same positive loss works for every refining sequence. The chosen
widths and scalar energy shifts may vary from grid to grid. -/
theorem fast :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : ℕ → ℕ) (d r e : ℕ → ℝ),
      Tendsto J atTop atTop → (∀ᶠ i in atTop, 0 < d i) → (∀ᶠ i in atTop, 0 < r i) →
      Fast (orbit J d r e) δ := by
  obtain ⟨T,δ,_,hδ,h⟩ := loss_witness
  refine ⟨δ,hδ,fun J d r e hJ hd hr =>
    ⟨hδ, orbit_unit, orbit_continuous, orbit_stationary, ?_⟩⟩
  intro k U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hp : ∀ᶠ i in atTop, 0 < d i ^ 2 * r i := by
    filter_upwards [hd,hr] with i h₁ h₂ using by positivity
  have hs := speed_top (W.index_top.comp hJ) hp
  obtain ⟨i,hi,hj,h₁,h₂,h₃⟩ := ((eventually_ge_atTop k).and
    ((hJ.eventually (eventually_ge_atTop 20)).and
      (hd.and (hr.and ((hs.const_div_atTop T).eventually_lt_const hε))))).exists
  obtain ⟨t,ht,hup,hl⟩ := h (J i) hj (d i) (r i) h₁ h₂
  refine ⟨i,hi,t,hball ?_,?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact hup.trans_lt h₃
  rw [orbit_loss]
  exact le_sub_comm.mp (hl _)

theorem no_ray (hJ : Tendsto J atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hr : ∀ᶠ i in atTop, 0 < r i) (e : ℕ → ℝ) :
    ∀ᵐ t : ℝ, ∀ v : Finite.Space, ‖v‖ = 1 →
      ¬ Tendsto (fun i => ‖⟪v,orbit J d r e i t⟫_ℂ‖^2) atTop (𝓝 1) := by
  obtain ⟨_,_,h⟩ := fast
  exact (h _ _ _ _ hJ hd hr).no_ray

theorem no_vector (hJ : Tendsto J atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hr : ∀ᶠ i in atTop, 0 < r i) (e : ℕ → ℝ) :
    ∀ᵐ t : ℝ, ∀ c : ℕ → ℂ, (∀ᶠ i in atTop, ‖c i‖ = 1) →
      ∀ v : Finite.Space, ¬ Tendsto (fun i => c i • orbit J d r e i t) atTop (𝓝 v) := by
  obtain ⟨_,_,h⟩ := fast
  exact (h _ _ _ _ hJ hd hr).no_vector

theorem no_return :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (J : ℕ → ℕ) (d r e : ℕ → ℝ),
      Tendsto J atTop atTop → (∀ᶠ i in atTop, 0 < d i) → (∀ᶠ i in atTop, 0 < r i) →
      ∀ᵐ t : ℝ, ∃ᶠ i in atTop, survival (J i) (d i) (r i) (e i) t < 1 - ε := by
  obtain ⟨δ,hδ,h⟩ := fast
  refine ⟨δ / 64, by positivity, ?_⟩
  intro J d r e hJ hd hr
  filter_upwards [(h _ _ _ e hJ hd hr).miss] with t ht
  exact (ht _ ground_unit).mono fun i hi => lt_sub_comm.mp hi

#print axioms fast
#print axioms no_ray
#print axioms no_vector
#print axioms no_return

end ADM.Split.Squeeze.Band
