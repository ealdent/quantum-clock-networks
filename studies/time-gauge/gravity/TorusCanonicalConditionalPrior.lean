import TorusCanonicalConditionalEstimate

/-! # Conditional laws from a single physical outcome at unknown scale -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}

theorem selected_mass [IsProbabilityMeasure μ] (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d)
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) (hb : MeasurableSet B) (hf : μ (frontier B) = 0) :
    Tendsto (fun h => selected β ρ w v E μ h (outputs d B h))
      (𝓝[>] (0:ℝ)) (𝓝 (μ.real B)) := by
  refine ((concentrates β ρ w he hv hc hm).mass hb hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (selected_display β ρ w v E d (he h hh) (hv h hh) hb).symm

theorem selected_nonrare [IsProbabilityMeasure μ] (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d)
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) (hb : MeasurableSet B) (hf : μ (frontier B) = 0)
    (hp : 0 < μ.real B) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, μ.real B / 2 < selected β ρ w v E μ h (outputs d B h) :=
  (selected_mass β ρ w he hv hc hm hb hf).eventually (lt_mem_nhds (half_lt_self hp))

theorem selected_flag_limit [IsProbabilityMeasure μ] (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hk : TracksFlag β ρ w v E keep g)
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) (hb : MeasurableSet B) (hf : μ (frontier B) = 0) :
    Tendsto (fun h => selected β ρ w v E μ h ((outputs d B h).filter (keep h)))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t in B, g t ∂μ)) := by
  have p := true_flag_limit β ρ w he hv hk hm B
  have q := (concentrates β ρ w he hv hc hm).mismatch_zero hb hf
  have pl := p.sub q
  have pu := p.add q
  rw [sub_zero] at pl
  rw [add_zero] at pu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' pl pu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have ht := (abs_le.mp (selected_error β ρ w (μ:=μ) (he h hh) (hv h hh) d keep hb)).1
    exact sub_le_iff_le_add'.mpr (by linarith)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht := (abs_le.mp (selected_error β ρ w (μ:=μ) (he h hh) (hv h hh) d keep hb)).2
  exact sub_le_iff_le_add'.mp ht

/-- The conditional limit holds for any fixed supported prior and any continuity
set of positive mass. The numerator is joint membership of two output events. -/
theorem flag_prior [IsProbabilityMeasure μ] (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hk : TracksFlag β ρ w v E keep g)
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) (hb : MeasurableSet B) (hf : μ (frontier B) = 0)
    (hp : 0 < μ.real B) :
    Tendsto (flag_given β ρ w v E d keep μ B) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ t in B, g t ∂μ) / μ.real B)) :=
  (selected_flag_limit β ρ w he hv hc hk hm hb hf).div
    (selected_mass β ρ w he hv hc hm hb hf) hp.ne'

/-- With the uniform log-scale prior, a positive-width bin returns the ordinary
average of the evolving flag probability over that interval. -/
theorem flag_interval (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) (hk : TracksFlag β ρ w v E keep g)
    {l r : ℝ} (hl : -a ≤ l) (hr : r ≤ a) (hlr : l < r) :
    Tendsto (flag_given β ρ w v E d keep (Pair.History.uniform a) (Icc l r))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in Icc l r, g t) / (r-l))) := by
  letI := uniform_prob w.pos
  have ha := w.pos
  have heq := Pair.History.uniform_real ha hl hr hlr.le
  have hp : 0 < (Pair.History.uniform a).real (Icc l r) := by
    rw [heq]
    exact div_pos (sub_pos.mpr hlr) (by positivity)
  have hlim := flag_prior β ρ w he hv hc hk (uniform_window a) measurableSet_Icc
    (Pair.History.bin_frontier a hlr.le) hp
  rw [heq] at hlim
  have hu : (∫ t in Icc l r, g t ∂Pair.History.uniform a) =
      (2*a)⁻¹ * ∫ t in Icc l r, g t := by
    rw [Pair.History.uniform,Measure.restrict_smul,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc hl hr),integral_smul_measure,
      ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hu, show ((2*a)⁻¹ * ∫ t in Icc l r, g t) / ((r-l)/(2*a)) =
      (∫ t in Icc l r, g t) / (r-l) by field_simp] at hlim
  exact hlim

#print axioms selected_mass
#print axioms selected_nonrare
#print axioms selected_flag_limit
#print axioms flag_prior
#print axioms flag_interval

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
