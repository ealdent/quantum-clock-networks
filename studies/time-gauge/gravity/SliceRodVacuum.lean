import SliceNeutralPointCompress

/-! # A single faithful vacuum test for ordered bounded continuous symbols -/
noncomputable section
namespace ADM.Slice.Rod
open Quantum AntiWick AntiWick.Infinite MeasureTheory Set
open TorusAtlas.Clip (Labels)
open scoped InnerProductSpace Topology Real ENNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 700000

/-- Every nonempty open set of a single complex oscillator has positive
mass under the normalized planar Gaussian. -/
theorem plane_open : Measure.IsOpenPosMeasure plane where
  open_pos U hu hne := by
    rw [plane_apply]
    apply (ENNReal.ofReal_pos.mpr _).ne'
    rw [integral_pos_iff_support_of_nonneg (fun z => (density_pos z).le)
      (density_integrable.integrableOn (s:=U))]
    have hs : Function.support density = univ := Set.eq_univ_of_forall fun z => (density_pos z).ne'
    rw [hs,Measure.restrict_apply_univ]
    exact hu.measure_pos volume hne

/-- Full support in the product topology, with no restriction on the
cardinality of the mode set. The proof tests finite cylinders only. -/
theorem law_open (κ : Type) : Measure.IsOpenPosMeasure (law κ) where
  open_pos U hu hne := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨s,V,hV,hs⟩ := isOpen_pi_iff.mp hu z hz
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [law,Measure.infinitePi_pi _ (fun i hi => (hV i hi).1.measurableSet)]
    haveI := plane_open
    rw [pos_iff_ne_zero,Finset.prod_ne_zero_iff]
    exact fun i hi => (hV i hi).1.measure_ne_zero plane ⟨z i,(hV i hi).2⟩

variable {f g : Labels → ℝ} {C D : ℝ}

theorem vacuum_integral (hf : Continuous f) (hb : ∀ z, |f z| ≤ C)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) f) :
    (⟪AntiWick.Infinite.vacuum,AntiWick.Infinite.physical f hf.measurable hb hi AntiWick.Infinite.vacuum⟫_ℂ).re = ∫ z, f z ∂law AllMode := by
  rw [AntiWick.Infinite.vacuum,physical_matrix,AntiWick.Infinite.matrix]
  simp [AntiWick.Infinite.coeff,AntiWick.Infinite.factorials,Bargmann.mono_zero,integral_complex_ofReal]

theorem physical_mono (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ z, |f z| ≤ C) (hd : ∀ z, |g z| ≤ D)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) f)
    (hj : ∀ j : I, Invariant (AntiWick.Infinite.component j) g)
    (hge : ∀ z, g z ≤ f z) (v : ↥neutral) :
    (⟪v,AntiWick.Infinite.physical g hg.measurable hd hj v⟫_ℂ).re ≤
      (⟪v,AntiWick.Infinite.physical f hf.measurable hb hi v⟫_ℂ).re :=
  AntiWick.Infinite.operator_mono g hg.measurable hd hf.measurable hb hge v.val

theorem vacuum_gap (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ z, |f z| ≤ C) (hd : ∀ z, |g z| ≤ D)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) f)
    (hj : ∀ j : I, Invariant (AntiWick.Infinite.component j) g)
    (hge : ∀ z, g z ≤ f z) (hgt : ∃ z, g z < f z) :
    (⟪AntiWick.Infinite.vacuum,AntiWick.Infinite.physical g hg.measurable hd hj AntiWick.Infinite.vacuum⟫_ℂ).re <
      (⟪AntiWick.Infinite.vacuum,AntiWick.Infinite.physical f hf.measurable hb hi AntiWick.Infinite.vacuum⟫_ℂ).re := by
  obtain ⟨z,hz⟩ := hgt
  haveI := law_open AllMode
  have hf' : Integrable f (law AllMode) :=
    Integrable.of_bound hf.measurable.aestronglyMeasurable C
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb w)
  have hg' : Integrable g (law AllMode) :=
    Integrable.of_bound hg.measurable.aestronglyMeasurable D
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hd w)
  rw [vacuum_integral hg hd hj,vacuum_integral hf hb hi,← sub_pos,← integral_sub hf' hg']
  exact integral_pos_of_integrable_nonneg_nonzero (hf.sub hg) (hf'.sub hg')
    (fun w => sub_nonneg.mpr (hge w)) (sub_ne_zero.mpr hz.ne')

/-- Equality on the one fixed unit vector suffices to identify ordered
symbols. The order hypothesis is essential to this argument. -/
theorem vacuum_eq_iff (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ z, |f z| ≤ C) (hd : ∀ z, |g z| ≤ D)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) f)
    (hj : ∀ j : I, Invariant (AntiWick.Infinite.component j) g)
    (hge : ∀ z, g z ≤ f z) :
    (⟪AntiWick.Infinite.vacuum,AntiWick.Infinite.physical g hg.measurable hd hj AntiWick.Infinite.vacuum⟫_ℂ).re =
      (⟪AntiWick.Infinite.vacuum,AntiWick.Infinite.physical f hf.measurable hb hi AntiWick.Infinite.vacuum⟫_ℂ).re ↔ g = f := by
  constructor
  · intro he
    funext z
    exact (hge z).eq_or_lt.resolve_right
      (fun h => (vacuum_gap hf hg hb hd hi hj hge ⟨z,h⟩).ne he)
  · intro he
    rw [vacuum_integral hg hd hj,vacuum_integral hf hb hi,he]

#print axioms plane_open
#print axioms law_open
#print axioms vacuum_integral
#print axioms physical_mono
#print axioms vacuum_gap
#print axioms vacuum_eq_iff
end ADM.Slice.Rod
