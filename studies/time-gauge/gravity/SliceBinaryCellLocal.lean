import SliceCyclic
import SliceHardyEnergyRange
import SliceBinaryCell

/-! # A nonzero positive-frequency state has no silent interval -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace BinaryCell
open MeasureTheory Pair Shift Hardy
theorem gate_exists {K : Set ℝ} (hk : MeasurableSet K) :
    ∃ P : Op H, Gate K P := by
  classical
  let f : ℝ → Bool := fun r => if r ∈ K then true else false
  have hm : Measurable f := Measurable.ite hk measurable_const measurable_const
  have he : {r | f r = true} = K := by ext r; simp [f]
  exact ⟨_,he ▸ proj_gate hm true⟩

theorem noHole (x : Space) {m d : ℝ} (hd : 0 < d)
    (hz : ∀ᵐ r ∂volume, |r-m| < d → embed x r = 0) : x = 0 := by
  let K := {r : ℝ | |r| < d/2}
  have hm : MeasurableSet K := measurableSet_lt (continuous_abs.measurable) measurable_const
  obtain ⟨P,g⟩ := gate_exists hm
  let A := P.comp embed.toContinuousLinearMap
  have h₀ : ∀ t : ℝ, |t-(-m)| < d/2 → A (Hardy.flow t x) = 0 := by
    intro t ht
    change P (U t (embed x)) = 0
    apply Lp.ext
    filter_upwards [g.acts (U t (embed x)),U_ae t (embed x),
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hz,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hp hu hr hzero
    rw [hp,hzero]
    by_cases h : r ∈ K
    · rw [indicator_of_mem h,hu]
      have h₁ := abs_lt.mp (show |r| < d/2 from h)
      have h₂ := abs_lt.mp ht
      exact hr (abs_lt.mpr (by constructor <;> linarith))
    · exact indicator_of_notMem h _
  have h₁ (q : ℚ) : ∀ᵐ r ∂volume, |r+(q:ℝ)| < d/2 → embed x r = 0 := by
    have h := Cyclic.vanish Hardy.group ((Hardy.lower_iff 0).mpr le_rfl) x A
      (half_pos hd) h₀ (q:ℝ)
    have ha : move P q (embed x) = 0 := by
      change unitary (-(q:ℝ)) (A (Hardy.flow q x)) = 0
      rw [h,map_zero]
    have hh := move_ae g.symbol (q:ℝ) (embed x)
    rw [ha] at hh
    filter_upwards [hh,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r he hzero hr
    rw [hzero,indicator_of_mem (show r+(q:ℝ) ∈ K from hr),one_mul] at he
    exact he.symm
  apply embed.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h₁,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hzero
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show -r-d/2 < -r+d/2 by linarith)
  rw [hzero]
  exact hr q (abs_lt.mpr (by constructor <;> linarith))
#print axioms gate_exists
#print axioms noHole

end BinaryCell

end ADM.Slice
