import VolumeBorn

/-! # A single log-volume and shape observation

The reference measure on the logarithmic volume axis is any chosen
probability measure. It is part of the apparatus. Conditioning on
successful detection will reweight it by the squared snapshot norm.
-/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe KG.Observe.Measurement MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000

abbrev logProduct (ν : Measure ℝ) := ν.prod (volume : Measure ℝ)

variable {v κ q : ℝ}

def frame (f : KG.State v (U κ q) κ) (p : ℝ × ℝ) : ℂ :=
  (gain κ p.1 : ℂ) * f.1 p

theorem frame_continuous (f : KG.State v (U κ q) κ) : Continuous (frame f) :=
  (Complex.continuous_ofReal.comp ((gain_continuous κ).comp continuous_fst)).mul
    f.2.1.smooth.continuous

theorem frame_ae (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) (s : ℝ) :
    ⇑(observe hv hq κ s (position 0 f)) =ᵐ[volume] fun x => frame f (s,x) := by
  rw [observe_position]
  filter_upwards [Lp.coeFn_smul (gain κ s : ℂ) (position s f), position_ae s f] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy]
  rfl

theorem frame_sq (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ)
    (s : ℝ) (S : Set ℝ) :
    (∫ x in S, ‖frame f (s,x)‖^2) =
      ∫ x in S, ‖observe hv hq κ s (position 0 f) x‖^2 := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (frame_ae hv hq f s)] with x hx
  rw [hx]

theorem frame_norm (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) (s : ℝ) :
    (∫ x, ‖frame f (s,x)‖^2) = ‖observe hv hq κ s (position 0 f)‖^2 := by
  simpa only [setIntegral_univ,← output_norm] using frame_sq hv hq f s univ

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem slice_integrable (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) (w : H) :
    Integrable (fun s => ‖observe hv hq κ s w‖^2) ν := by
  apply Integrable.mono' (integrable_const (‖w‖^2))
    ((observe_continuous hv hq κ w).norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (observe_bound hv hq κ s w) 2

theorem frame_integrable (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) :
    Integrable (fun p => ‖frame f p‖^2) (logProduct ν) := by
  refine (integrable_prod_iff ((frame_continuous f).norm.pow 2).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun s => ?_, ?_⟩
  · have h := (memLp_congr_ae (frame_ae hv hq f s)).mp (Lp.memLp _)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  · simp only [Real.norm_eq_abs,abs_pow,abs_norm,frame_norm hv hq]
    exact slice_integrable ν hv hq κ _

theorem frame_mem (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) :
    MemLp (frame f) 2 (logProduct ν) :=
  (memLp_two_iff_integrable_sq_norm (frame_continuous f).aestronglyMeasurable).mpr
    (frame_integrable ν hv hq f)

def jointCore (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) :
    KG.State v (U κ q) κ →ₗ[ℂ] Output (logProduct ν) where
  toFun f := (frame_mem ν hv hq f).toLp _
  map_add' f h := by
    apply Lp.ext
    filter_upwards [(frame_mem ν hv hq (f+h)).coeFn_toLp, (frame_mem ν hv hq f).coeFn_toLp,
      (frame_mem ν hv hq h).coeFn_toLp,Lp.coeFn_add ((frame_mem ν hv hq f).toLp _)
        ((frame_mem ν hv hq h).toLp _)] with p hx hy hz ht
    simp only [hx,ht,hy,hz,frame,Submodule.coe_add,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(frame_mem ν hv hq (c • f)).coeFn_toLp,
      (frame_mem ν hv hq f).coeFn_toLp,Lp.coeFn_smul c ((frame_mem ν hv hq f).toLp _)]
      with p hx hy hz
    simp only [RingHom.id_apply,hx,hz,hy,Pi.smul_apply,frame,Submodule.coe_smul_of_tower,smul_eq_mul]
    ring

#print axioms frame_ae
#print axioms frame_norm
#print axioms slice_integrable
#print axioms frame_integrable
#print axioms frame_mem
#print axioms jointCore
end ADM.Cone.Volume
