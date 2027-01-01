import GowdyPhysicalLaw
import GowdyStatLaw

/-! # Position projections on the residual physical space

The same quadrature projectors support two different readings. Fixed
scaled units give an area-independent apparatus. The raw units require
an area label for converting the result.
-/
noncomputable section
namespace ADM.Gowdy.Physical
open MeasureTheory Set Position₂ UV UV.Stat
open Weyl (Time)
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000

def adjusted (c r : Tower) : Tower := fun i => Real.sqrt (c i^2 * r i)

theorem adjusted_measurable (c : Tower) : Measurable (adjusted c) := by
  unfold adjusted
  fun_prop

theorem radius_eq (c : Tower) :
    radii ∘ convert c = adjusted c ∘ amplitudes := by
  funext z i
  change Real.sqrt ((c i*(z i).1)^2+(c i*(z i).2)^2) =
    Real.sqrt (c i^2*((z i).1^2+(z i).2^2))
  rw [mul_pow,mul_pow,mul_add]

def radial (c : Tower) {B : Set Tower} (hb : MeasurableSet B) : fixed →L[ℂ] fixed :=
  event ((adjusted_measurable c) hb)

theorem radial_probability (s t : Time) (c : Tower) {B : Set Tower} (hb : MeasurableSet B) :
    (((distribution s t).map (convert c)).map radii).real B =
      ‖radial c hb (state s t)‖^2 := by
  rw [Measure.real,Measure.map_map measurable_radii (convert_measurable c),radius_eq,
    ← Measure.map_map (adjusted_measurable c) amplitudes_measurable,
    Measure.map_apply (adjusted_measurable c) hb]
  unfold distribution radial
  rw [event_probability _ _,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem scaled_probability (s t : Time) {B : Set Tower} (hb : MeasurableSet B) :
    (scaledRadiusLaw s t).real B = ‖radial scaledUnits hb (state s t)‖^2 := by
  rw [← radial_probability,scaled_law]
  rfl

theorem raw_probability (s t : Time) {B : Set Tower} (hb : MeasurableSet B) :
    (radiusLaw s t).real B = ‖radial (rawUnits t) hb (state s t)‖^2 := by
  rw [← radial_probability,raw_law]
  rfl

def cut (i : ℕ) (a : ℝ) := {x : Tower | a < x i}

theorem cut_measurable (i : ℕ) (a : ℝ) : MeasurableSet (cut i a) :=
  measurableSet_lt measurable_const (measurable_pi_apply i)

def threshold (i : ℕ) (a : ℝ) : fixed →L[ℂ] fixed := event (cut_measurable i a)

theorem panel_eq (c : Tower) (i : ℕ) (a : ℝ) (z : Config) :
    adjusted c (amplitudes z) ∈ panel i a ↔
    a < freq i * (c i ^ 2 * amplitudes z i) := by
  change a < freq i * Real.sqrt (c i ^ 2 * amplitudes z i) ^ 2 ↔ _
  rw [Real.sq_sqrt (show 0 ≤ c i^2 * amplitudes z i by
    unfold amplitudes Weyl.radius; positivity)]

theorem radial_cut (c : Tower) (i : ℕ) (a b : ℝ)
    (he : ∀ x : ℝ, a < freq i * (c i^2 * x) ↔ b < x) :
    radial c (panel_measurable i a) = threshold i b := by
  have eq : amplitudes ⁻¹' (adjusted c ⁻¹' panel i a) = amplitudes ⁻¹' cut i b := by
    ext z
    exact (panel_eq c i a z).trans (he _)
  have hc {U V : Set Config} (hu : MeasurableSet U) (hv : MeasurableSet V) (e : U = V) :
      project hu = project hv := by cases e; rfl
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [radial,threshold,event_val,event_val,hc _ _ eq]

theorem scaled_cut (i : ℕ) (a : ℝ) :
    radial scaledUnits (panel_measurable i a) = threshold i a := by
  apply radial_cut
  intro x
  have hk := freq_pos i
  rw [scaledUnits,div_pow,Real.sq_sqrt hk.le]
  field_simp

theorem raw_cut (t : Time) (i : ℕ) (a : ℝ) :
    radial (rawUnits t) (panel_measurable i a) = threshold i (a*t) := by
  apply radial_cut
  intro x
  have hk := freq_pos i
  have ht := t.property
  rw [rawUnits,div_pow,Real.sq_sqrt (mul_pos hk ht).le]
  field_simp
  exact lt_div_iff₀ (show 0 < t.val from ht)

theorem threshold_probability (s t : Time) (i : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ‖threshold i a (state s t)‖^2 = Real.exp (-a/(Fock.transfer s t i).position) := by
  rw [← scaled_cut,← scaled_probability]
  exact scaled_tail s.property t.property i ha

#print axioms radial_probability
#print axioms scaled_probability
#print axioms raw_probability
#print axioms scaled_cut
#print axioms raw_cut
#print axioms threshold_probability
end ADM.Gowdy.Physical
