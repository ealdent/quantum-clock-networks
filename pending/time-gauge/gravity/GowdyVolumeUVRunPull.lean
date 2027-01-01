import GowdyVolumeUVRunBase

/-! # The moving half-line projection has trivial limiting remainder

The exact half-line commutation defect identifies distances between the
pulled-back projections with changes of scalar mass. Thus a limiting
projection exists strongly. Its forward range, or its backward kernel,
would consist of trapped states.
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

/-- The sharp left event at reciprocal time `t`, in the initial representation. -/
def pull (c t : ℝ) (x : Kin E) : Kin E := run (-t) (half c (run t x))

theorem pull_norm (c t : ℝ) (x : Kin E) :
    ‖pull c t x‖ ^ 2 = mass c (run t x) := by
  rw [pull,LinearIsometryEquiv.norm_map,half_sq]

theorem run_pull (c t : ℝ) (x : Kin E) :
    run t (pull c t x) = half c (run t x) := by
  rw [pull,← run_add,add_neg_cancel,run_zero]

theorem pull_dist (c s t : ℝ) (x : Kin E) :
    dist (pull c s x) (pull c t x) ^ 2 =
      |mass c (run s x) - mass c (run t x)| := by
  have h := half_gap c (s + -t) (run t x)
  rw [← run_add,add_assoc,neg_add_cancel,add_zero] at h
  rw [dist_eq_norm, ← (run s).norm_map, map_sub, run_pull, pull, ← run_add]
  exact h

theorem pull_limit [u.NeBot] (hu : u = atTop ∨ u = atBot) (c : ℝ) (x : Kin E) :
    ∃ y : Kin E, Tendsto (fun t => pull c t x) u (𝓝 y) := by
  obtain ⟨a,ha⟩ := mass_limit hu x c
  refine CompleteSpace.complete (f := map (fun t => pull c t x) u) ?_
  apply cauchy_map_iff'.mpr
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun p : ℝ × ℝ => dist (mass c (run p.1 x)) (mass c (run p.2 x)))
      (u ×ˢ u) (𝓝 (dist a a)) := (ha.comp tendsto_fst).dist (ha.comp tendsto_snd)
  rw [dist_self] at hd
  have hs := hd.sqrt
  rw [Real.sqrt_zero] at hs
  exact hs.congr fun p => by rw [Real.dist_eq,← pull_dist,Real.sqrt_sq dist_nonneg]

private theorem earlier {s t : ℝ} (hst : s ≤ t) (c : ℝ) (x : Kin E) :
    mass c (run s (pull c t x)) = ‖pull c t x‖ ^ 2 := by
  have ht : mass c (run t (pull c t x)) = ‖pull c t x‖ ^ 2 := by
    rw [run_pull,← half_sq, half_idem, pull, LinearIsometryEquiv.norm_map]
  have hp := VolumeTight.partition (run s (pull c t x)) c
  rw [LinearIsometryEquiv.norm_map] at hp
  exact le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hp)
    (ht.symm.le.trans (mass_antitone c (pull c t x) hst))

private theorem later {s t : ℝ} (hts : t ≤ s) (c : ℝ) (x : Kin E) :
    mass c (run s (x - pull c t x)) = 0 := by
  have ht : mass c (run t (x - pull c t x)) = 0 := by
    rw [map_sub,run_pull,← half_sq,VolumeDetectLaw.half_sub,half_idem,sub_self,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact le_antisymm ((mass_antitone c (x - pull c t x) hts).trans_eq ht) (sq_nonneg _)

private theorem continuous_mass (c s : ℝ) :
    Continuous (fun z : Kin E => mass c (run s z)) :=
  ((left c).continuous.comp (fourier.continuous.comp (run s).continuous)).norm.pow 2

theorem pull_top (c : ℝ) (x : Kin E) :
    Tendsto (fun t => pull c t x) atTop (𝓝 0) := by
  obtain ⟨y,hy⟩ := pull_limit (u := atTop) (Or.inl rfl) c x
  have he (s : ℝ) : mass c (run s y) = ‖y‖ ^ 2 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((continuous_mass c s).tendsto y).comp hy) (hy.norm.pow 2) ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact earlier ht c x
  rwa [trapped_zero (Or.inl he)] at hy

theorem pull_bot (c : ℝ) (x : Kin E) :
    Tendsto (fun t => pull c t x) atBot (𝓝 x) := by
  obtain ⟨y,hy⟩ := pull_limit (u := atBot) (Or.inr rfl) c x
  have he (s : ℝ) : mass c (run s (x - y)) = 0 := by
    have hz := (tendsto_const_nhds (x := x)).sub hy
    refine tendsto_nhds_unique_of_eventuallyEq
      (((continuous_mass c s).tendsto (x-y)).comp hz) tendsto_const_nhds ?_
    filter_upwards [eventually_le_atBot s] with t ht
    exact later ht c x
  rwa [← sub_eq_zero.mp (trapped_zero (Or.inr he))] at hy

#print axioms pull
#print axioms pull_norm
#print axioms run_pull
#print axioms pull_dist
#print axioms pull_limit
#print axioms pull_top
#print axioms pull_bot
end ADM.Gowdy.VolumeUVRun
