import GowdyVolumeDetectLaw

/-! # No nonzero reciprocal orbit stays in a fixed half-line

At either end of the time axis, monotonicity gives a limit for every
threshold. The extra step of duration one is then invisible to those
readings. The momentum distribution is fixed, so the detection theorem
excludes position tightness of any unit orbit.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVRun
open History (Kin)
open Filter MeasureTheory
open VolumeSubtract (run mass run_zero run_cancel run_add mass_antitone mass_le)
open VolumeFlow (left right left_tail right_tail)
open VolumeDetectLaw (half half_sq half_gap half_idem half_sub)
open VolumeTight (TightPosition)
open ArealFourier (fourier)
open scoped Topology
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x y : Kin E} {c : ℝ} {u : Filter ℝ}

private theorem mass_bound (x : Kin E) (c : ℝ) : mass c x ≤ ‖x‖ ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (VolumeTight.partition x c)

theorem mass_limit (hu : u = atTop ∨ u = atBot) (x : Kin E) (c : ℝ) :
    ∃ a : ℝ, Tendsto (fun t => mass c (run t x)) u (𝓝 a) := by
  rcases hu with rfl | rfl
  · refine ⟨_,tendsto_atTop_ciInf (mass_antitone c x) ⟨0,?_⟩⟩
    rintro _ ⟨t,rfl⟩
    exact sq_nonneg _
  · refine ⟨_,tendsto_atBot_ciSup (mass_antitone c x) ⟨‖x‖^2,?_⟩⟩
    rintro _ ⟨t,rfl⟩
    exact (mass_bound (run t x) c).trans_eq (by rw [LinearIsometryEquiv.norm_map])

private theorem scale_tight (u : Filter ℝ) (x : Kin E) :
    VolumeEscape.ScaleTight (E := fun _ => E) u (fun t => run t x) := by
  intro ε hε
  obtain ⟨R,hR,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp (VolumeCurrent.cut_tendsto x) ε hε)).exists
  refine ⟨R,hR,Eventually.of_forall fun t => ?_⟩
  rw [VolumeTight.scale_error, norm_sub_rev, ← dist_eq_norm]
  exact he

theorem not_tight [u.NeBot] (hu : u = atTop ∨ u = atBot) (hx : ‖x‖ = 1) :
    ¬ TightPosition (E := fun _ => E) u (fun t => run t x) := by
  intro hp
  have hs : Tendsto (fun t : ℝ => 1+t) u u := by
    rcases hu with rfl | rfl
    · exact tendsto_atTop_add_const_left _ 1 tendsto_id
    · exact tendsto_atBot_add_const_left _ 1 tendsto_id
  have hn : ∀ᶠ t in u, ‖run t x‖ = 1 :=
    Eventually.of_forall fun t => ((run t).norm_map x).trans hx
  have ht : Tendsto (fun _ : ℝ => (1:ℝ)) u (𝓝 0) := by
    refine VolumeDetectLaw.necessary (E := fun _ => E) (X := fun t => run t x)
      (t := fun _ => 1) hn hp (scale_tight u x) ?_
    intro c
    obtain ⟨a,ha⟩ := mass_limit hu x c
    simpa only [Function.comp_def,run_add,sub_self] using (ha.comp hs).sub ha
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

private theorem tight_forward (x : Kin E) (he : ∀ t, mass c (run t x) = ‖x‖ ^ 2) :
    TightPosition (E := fun _ => E) atTop (fun t => run t x) := by
  constructor
  · intro ε hε
    have hl := (left_tail 0 (fourier x)).pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hl
    obtain ⟨a,ha⟩ := (hl.eventually_lt_const hε).exists
    refine ⟨0-3/4*a,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (mass_le ht (0-3/4*a) x).trans_lt ha
  · intro ε hε
    refine ⟨c,Eventually.of_forall fun t => ?_⟩
    have hp := VolumeTight.partition (run t x) c
    rw [he,LinearIsometryEquiv.norm_map] at hp
    linarith only [hp,hε]

private theorem tight_backward (x : Kin E) (he : ∀ t, mass c (run t x) = 0) :
    TightPosition (E := fun _ => E) atBot (fun t => run t x) := by
  constructor
  · intro ε hε
    exact ⟨c,Eventually.of_forall fun t => (he t).trans_lt hε⟩
  · intro ε hε
    have hr := (right_tail 0 (fourier x)).pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hr
    obtain ⟨a,ha⟩ := (hr.eventually_lt_const hε).exists
    let r : ℝ := 0 + 3/4*a
    refine ⟨r,?_⟩
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    have hm : mass r x ≤ mass r (run t x) := by
      simpa only [run_zero] using mass_antitone r x ht
    have hp := VolumeTight.partition (run t x) r
    rw [LinearIsometryEquiv.norm_map] at hp
    change ‖right r (fourier x)‖ ^ 2 < ε at ha
    linarith only [hm,hp,VolumeTight.partition x r,ha]

/-- There is no nonzero orbit supported on either side of a fixed threshold. -/
theorem trapped_zero
    (he : (∀ t, mass c (run t x) = ‖x‖ ^ 2) ∨ (∀ t, mass c (run t x) = 0)) : x = 0 := by
  by_contra hx
  let z := (‖x‖:ℂ)⁻¹
  have hn : ‖z • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  have hs (t : ℝ) : mass c (run t (z • x)) = ‖z‖ ^ 2 * mass c (run t x) := by
    rw [mass, mass, map_smul, map_smul, map_smul, norm_smul, mul_pow]
  rcases he with h | h
  · exact not_tight (u := atTop) (Or.inl rfl) hn (tight_forward (c := c) _ fun t =>
      by rw [hs,h,norm_smul,mul_pow])
  · exact not_tight (u := atBot) (Or.inr rfl) hn (tight_backward (c := c) _ fun t =>
      by rw [hs,h,mul_zero])

#print axioms mass_limit
#print axioms not_tight
#print axioms trapped_zero
end ADM.Gowdy.VolumeUVRun
