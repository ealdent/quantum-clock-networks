import ProfilesReadings
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# An extra covariance postulate on the whole difference line

Translating unit-height interval packets isometrically determines the reference
measure up to scale. This is an extra postulate about comparing differences.
It does not follow from a simultaneous translation of the two clock readings.
-/

noncomputable section
namespace RelativeProfiles
open MeasureTheory Set Filter

abbrev Full (μ : Measure ℝ) := Lp ℂ 2 μ

section Translation
variable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]

def box (a b : ℝ) : Full μ :=
  indicatorConstLp (s := Ioc a b) 2 measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ)

theorem box_ae (a b : ℝ) :
    ⇑(box μ a b) =ᵐ[μ] (Ioc a b).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn

theorem box_norm (a b : ℝ) : ‖box μ a b‖ ^ 2 = μ.real (Ioc a b) := by
  rw [box, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

/-- The hypothesis requires no group law and only specifies the action on
    unnormalized interval packets. A weight correction would change it. -/
def TranslationCovariant : Prop :=
  ∀ t : ℝ, ∃ U : Full μ →ₗᵢ[ℂ] Full μ, ∀ a b, U (box μ a b) = box μ (a-t) (b-t)

private theorem shifted (t a b : ℝ) :
    (fun x => t + x) ⁻¹' Ioc a b = Ioc (a-t) (b-t) := by
  ext x
  simp only [mem_preimage, mem_Ioc]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

theorem invariant (h : TranslationCovariant μ) : μ.IsAddLeftInvariant := by
  constructor
  intro t
  obtain ⟨U, hU⟩ := h t
  symm
  refine Measure.ext_of_Ioc μ _ fun a b _ => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioc, shifted]
  apply (ENNReal.toReal_eq_toReal_iff' measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne).mp
  rw [← measureReal_def, ← measureReal_def, ← box_norm, ← box_norm, ← hU, U.norm_map]

/-- This choice of unweighted action actually exists. -/
theorem lebesgue_covariant : TranslationCovariant volume := by
  intro t
  have h := measurePreserving_add_left (volume : Measure ℝ) t
  refine ⟨Lp.compMeasurePreservingₗᵢ ℂ _ h, fun a b => ?_⟩
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (box volume a b) h).trans
    (EventuallyEq.trans ?_ (box_ae volume (a-t) (b-t)).symm)
  filter_upwards [h.quasiMeasurePreserving.ae (box_ae volume a b)] with x hx
  change box volume a b (t+x) = (Ioc (a-t) (b-t)).indicator _ x
  rw [hx, ← shifted]
  by_cases he : t+x ∈ Ioc a b
  · rw [indicator_of_mem he, indicator_of_mem (mem_preimage.mpr he)]
  · rw [indicator_of_notMem he, indicator_of_notMem (fun e => he (mem_preimage.mp e))]

theorem selected (h : TranslationCovariant μ) : μ = μ (Icc 0 1) • volume := by
  letI := invariant μ h
  let K : TopologicalSpace.PositiveCompacts ℝ :=
    ⟨⟨Icc 0 1, isCompact_Icc⟩, by
      change (interior (Icc (0 : ℝ) 1)).Nonempty
      rw [interior_Icc]
      exact nonempty_Ioo.mpr zero_lt_one⟩
  have hk : Measure.addHaarMeasure K = volume := by
    apply (Measure.addHaarMeasure_eq_iff K _).mpr
    change volume (Icc (0 : ℝ) 1) = 1
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact (Measure.addHaarMeasure_unique μ K).trans (by rw [hk]; rfl)

theorem normalized_selection (h : TranslationCovariant μ) (h₁ : μ (Icc 0 1) = 1) :
    μ = volume := (selected μ h).trans (by rw [h₁, one_smul])

theorem sector_not_covariant : ¬ TranslationCovariant ν := by
  intro h
  have e := normalized_selection ν h (by
    rw [ν, Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one])
  have q := total
  rw [e, Real.volume_univ] at q
  exact ENNReal.one_ne_top q.symm

end Translation

/-- With the first reading fixed positive, only this part of the full
    difference spectrum has a positive second reading. -/
def accessible (t : ℝ) := Ioi (-t)

theorem accessible_iff (d t : ℝ) :
    max 0 (-d) < t ↔ 0 < t ∧ d ∈ accessible t := by
  rw [max_lt_iff, accessible, mem_Ioi, neg_lt]

theorem gain (s t : ℝ) :
    volume (accessible t \ accessible s) = ENNReal.ofReal (t - s) := by
  have h : accessible t \ accessible s = Ioc (-t) (-s) := by
    ext d
    simp [accessible]
  rw [h, Real.volume_Ioc, neg_sub_neg]

theorem sector_stable {t : ℝ} (h : 0 < t) : ν.restrict (accessible t) = ν := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
  exact (neg_neg_of_pos h).trans_le hd.1

private def extend (y : H) : Full volume :=
  ((memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp y)).toLp _

private theorem extend_ae (y : H) :
    ⇑(extend y) =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (⇑y) := MemLp.coeFn_toLp _

/-- The fixed sector is a genuine Hilbert subspace by extension by zero. -/
def embed : H →ₗᵢ[ℂ] Full volume where
  toFun := extend
  map_add' y z := by
    apply Lp.ext
    filter_upwards [extend_ae (y + z), extend_ae y, extend_ae z,
      (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add y z),
      Lp.coeFn_add (extend y) (extend z)] with x h hy hz e k
    rw [h, k, Pi.add_apply, hy, hz]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, e hx]; rfl
    · simp [hx]
  map_smul' c y := by
    apply Lp.ext
    filter_upwards [extend_ae (c • y), extend_ae y,
      (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c y),
      Lp.coeFn_smul c (extend y)] with x h hy e k
    rw [h, RingHom.id_apply, k, Pi.smul_apply, hy]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx, e hx]; rfl
    · simp [hx]
  norm_map' y := by
    change ‖extend y‖ = ‖y‖
    rw [extend, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc,
      Lp.norm_def]

def gate (s : Set ℝ) (hs : MeasurableSet s) (z : Full volume) : Full volume :=
  ((Lp.memLp z).indicator hs).toLp _

theorem gate_ae (s : Set ℝ) (hs : MeasurableSet s) (z : Full volume) :
    ⇑(gate s hs z) =ᵐ[volume] s.indicator (⇑z) := MemLp.coeFn_toLp _

/-- Conditional Born ratio on the full line. A nonzero denominator is
    required for a probability interpretation. -/
def fullProbability (t c : ℝ) (z : Full volume) : ℝ :=
  let active := gate (accessible t) measurableSet_Ioi z
  ‖gate (Iic (c - t)) measurableSet_Iic active‖ ^ 2 / ‖active‖ ^ 2

theorem active_embed {t : ℝ} (h : 0 < t) (y : H) :
    gate (accessible t) measurableSet_Ioi (embed y) = embed y := by
  apply Lp.ext
  filter_upwards [gate_ae (accessible t) measurableSet_Ioi (embed y), extend_ae y] with d a b
  change embed y d = _ at b
  rw [a]
  by_cases hd : d ∈ accessible t
  · rw [indicator_of_mem hd]
  · have e : d ∉ Icc (0 : ℝ) 1 := fun k => hd ((neg_neg_of_pos h).trans_le k.1)
    rw [indicator_of_notMem hd, b, indicator_of_notMem e]

theorem gate_embed (r : ℝ) (y : H) :
    gate (Iic r) measurableSet_Iic (embed y) = embed (cutoff r y) := by
  apply Lp.ext
  filter_upwards [gate_ae (Iic r) measurableSet_Iic (embed y), extend_ae y,
    extend_ae (cutoff r y), (ae_restrict_iff' measurableSet_Icc).mp (cutoff_ae r y)] with d a b c e
  change embed y d = _ at b
  change embed (cutoff r y) d = _ at c
  rw [a, c]
  by_cases hd : d ∈ Icc (0 : ℝ) 1
  · by_cases he : d ∈ Iic r <;> simp [hd, he, b, e hd]
  · by_cases he : d ∈ Iic r <;> simp [hd, he, b]

theorem stable_probability {t : ℝ} (h : 0 < t) (c : ℝ) {y : H} (hy : y ≠ 0) :
    0 < ‖gate (accessible t) measurableSet_Ioi (embed y)‖ ^ 2 ∧
    fullProbability t c (embed y) = probability t c y := by
  rw [fullProbability, active_embed h, gate_embed, embed.norm_map, embed.norm_map]
  exact ⟨pow_pos (norm_pos_iff.mpr hy) 2, rfl⟩

#print axioms lebesgue_covariant
#print axioms selected
#print axioms normalized_selection
#print axioms sector_not_covariant
#print axioms accessible_iff
#print axioms gain
#print axioms embed
#print axioms stable_probability
end RelativeProfiles
