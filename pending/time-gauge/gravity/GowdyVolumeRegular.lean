import GowdyVolumeRegularFlux
import GowdyVolumeEscapeCrossing

/-! # Anti-concentration and continuity of logarithmic clock laws

The crossing law of a unit-width packet is dominated locally by a
constant multiple of Lebesgue measure. The constants below depend
on the norm and the reciprocal energy, independently of the location
of the signed momentum interval or the dimension of the fibre. -/

noncomputable section
namespace ADM.Gowdy.VolumeRegular
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumePack (OnInterval)
open scoped Topology InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {s R a b c t H : ℝ}

open VolumeCrossing (crossing)
variable (A : Model E)

theorem event_bound (c : ℝ) (hx : OnInterval s x) (hz : TimesK z x)
    {S : Set ℝ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hH : ∀ t ∈ S, VolumeTravel.energy A z t ≤ H) :
    ((crossing A c).μ x).real S ≤
      volume.real S * (3/4 * ‖x‖^2 + H) / (2*Real.pi) := by
  have hR : 0 ≤ |s|+1 := by positivity
  have hB := (reciprocal_support hx hz).band
  rw [flux_real A c hR hz hx.band hB hS]
  refine (setIntegral_mono_on (flux_integrable A c hR hz hx.band hB).integrableOn
    (integrableOn_const (C := (3/4 * ‖x‖^2 + H)/(2*Real.pi)) hf) hS ?_).trans_eq ?_
  · intro t ht
    exact (flux_bound A (|s|+1) t c hx hz).trans
      (div_le_div_of_nonneg_right (add_le_add le_rfl (hH t ht)) (by positivity))
  · rw [setIntegral_const,smul_eq_mul,mul_div_assoc]

theorem interval_bound (c : ℝ) (hab : a ≤ b) (hx : OnInterval s x) (hz : TimesK z x)
    (hH : ∀ t ∈ Icc a b, VolumeTravel.energy A z t ≤ H) :
    ((crossing A c).μ x).real (Ioc a b) ≤
      (b-a)*(3/4 * ‖x‖^2 + H) / (2*Real.pi) := by
  have hf : volume (Ioc a b) ≠ ⊤ := by rw [Real.volume_Ioc]; finiteness
  simpa only [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab)] using
    event_bound A c hx hz measurableSet_Ioc hf (fun t ht => hH t (Ioc_subset_Icc_self ht))

theorem below_bound (c : ℝ) (hab : a ≤ b) (hx : OnInterval s x) (hz : TimesK z x)
    (hH : ∀ t ∈ Icc a b, VolumeTravel.energy A z t ≤ H) :
    below A x a c - below A x b c ≤ (b-a)*(3/4 * ‖x‖^2 + H) / (2*Real.pi) := by
  have h := interval_bound A c hab hx hz hH
  rw [real_between A c hab,← eq_sub_iff_add_eq.mpr (below_add A x a c)] at h
  exact h

theorem area_bound (c : ℝ) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hx : OnInterval s x) (hz : TimesK z x)
    (hH : ∀ t ∈ Icc a b, VolumeTravel.energy A z t ≤ H) :
    |below A x u c - below A x v c| ≤ |u-v| * (3/4 * ‖x‖^2 + H) / (2*Real.pi) := by
  rcases le_total u v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (below_antitone A x c h)),abs_sub_comm u,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact below_bound A c h hx hz (fun t ht => hH t (Icc_subset_Icc hu.1 hv.2 ht))
  rw [abs_sub_comm (below A x u c),abs_of_nonneg (sub_nonneg.mpr (below_antitone A x c h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact below_bound A c h hx hz (fun t ht => hH t (Icc_subset_Icc hv.1 hu.2 ht))

theorem volume_bound (t c d : ℝ) (hx : OnInterval s x) :
    |below A x t c - below A x t d| ≤ |c-d|/(2*Real.pi) * ‖x‖^2 := by
  rcases le_total c d with h|h
  · rw [abs_sub_comm (below A x t c),abs_of_nonneg (sub_nonneg.mpr (monotone_volume A x t h)),
      abs_sub_comm c,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hx.below_bound A t h
  rw [abs_of_nonneg (sub_nonneg.mpr (monotone_volume A x t h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact hx.below_bound A t h

theorem joint_bound (c d : ℝ) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hx : OnInterval s x) (hz : TimesK z x)
    (hH : ∀ t ∈ Icc a b, VolumeTravel.energy A z t ≤ H) :
    |below A x u c - below A x v d| ≤
      (|u-v| * (3/4 * ‖x‖^2 + H) + |c-d| * ‖x‖^2) / (2*Real.pi) := by
  refine (abs_sub_le _ (below A x v c) _).trans ?_
  refine (add_le_add (area_bound A c hu hv hx hz hH) (volume_bound A v c d hx)).trans_eq ?_
  ring

#print axioms event_bound
#print axioms interval_bound
#print axioms below_bound
#print axioms area_bound
#print axioms volume_bound
#print axioms joint_bound

end ADM.Gowdy.VolumeRegular
