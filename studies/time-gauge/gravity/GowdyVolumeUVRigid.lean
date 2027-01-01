import GowdyVolumeUVRigidBase

/-! # Residual shifts and limiting quantum volume laws

For a unit incoming norm limit, convergence to a probability law at all
thresholds is equivalent to finite convergence of the residual translation.
This is also equivalent to norm convergence of the outgoing states.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVRigid
open History Filter Set VolumeUVCdf
open ArealFree (W)
open scoped Topology
set_option maxHeartbeats 650000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} {l : Filter ι} {x : ι → Kin E} {y : Kin E}
variable {d : ι → ℝ} {r s : ℝ} {M : ℝ → ℝ} {S : Set ℝ}

variable [l.NeBot]

/-- Both endpoint conditions can be weakened to the existence of two suitable probes. -/
theorem recover (hx : Tendsto x l (𝓝 y)) (hy : y ≠ 0)
    (hm : ∀ c, Tendsto (fun i => cdf (W 0 (d i) (x i)) c) l (𝓝 (M c)))
    (ha : ∃ a, M a < ‖y‖ ^ 2) (hb : ∃ b, 0 < M b) :
    ∃ r : ℝ, Tendsto d l (𝓝 r) ∧ ∀ c, M c = cdf y (c-r) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨r,hr,hl⟩ := recover_dense hx hy dense_univ (M := M) (d := d)
    (fun c _ => hm c) ⟨a,mem_univ _,ha⟩ ⟨b,mem_univ _,hb⟩
  exact ⟨r,hr,fun c => hl c (mem_univ _)⟩

/-- Exact identification of any candidate finite shift from threshold readings. -/
theorem cdf_target_iff (hx : Tendsto x l (𝓝 y)) (hy : y ≠ 0) (d : ι → ℝ) (r : ℝ) :
    (∀ c, Tendsto (fun i => cdf (W 0 (d i) (x i)) c) l (𝓝 (cdf y (c-r)))) ↔
      Tendsto d l (𝓝 r) := by
  refine ⟨fun hm => ?_, fun hd => cdf_translate hx hd⟩
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hy)
  obtain ⟨a,ha⟩ := ((cdf_bot y).eventually_lt_const hp).exists
  obtain ⟨b,hb⟩ := ((cdf_top y).eventually_const_lt hp).exists
  obtain ⟨s,hs,he⟩ := recover hx hy (M := fun c => cdf y (c-r)) (d := d) hm
    ⟨a+r, by simpa only [add_sub_cancel_right] using ha⟩
    ⟨b+r, by simpa only [add_sub_cancel_right] using hb⟩
  rwa [cdf_injective hy he]

/-- The unique limiting law is the translation of the incoming one. -/
theorem identify (hx : Tendsto x l (𝓝 y)) (hy : ‖y‖ = 1)
    (hb : Tendsto M atBot (𝓝 0)) (ht : Tendsto M atTop (𝓝 1))
    (hm : ∀ c, Tendsto (fun i => cdf (W 0 (d i) (x i)) c) l (𝓝 (M c))) :
    ∃ r : ℝ, Tendsto d l (𝓝 r) ∧ ∀ c, M c = cdf y (c-r) := by
  have hp : 0 < ‖y‖ ^ 2 := by rw [hy,one_pow]; exact zero_lt_one
  exact recover hx (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) hm
    (hb.eventually_lt_const hp).exists (ht.eventually_const_lt zero_lt_one).exists

theorem cdf_iff (hx : Tendsto x l (𝓝 y)) (hy : ‖y‖ = 1) (d : ι → ℝ) :
    (∃ M : ℝ → ℝ, Tendsto M atBot (𝓝 0) ∧ Tendsto M atTop (𝓝 1) ∧
      ∀ c, Tendsto (fun i => cdf (W 0 (d i) (x i)) c) l (𝓝 (M c))) ↔
    ∃ r : ℝ, Tendsto d l (𝓝 r) := by
  constructor
  · rintro ⟨M,hb,ht,hm⟩
    obtain ⟨r,hr,_⟩ := identify hx hy hb ht hm
    exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩
    refine ⟨cdf (W 0 r y), cdf_bot _, ?_, cdf_fixed (shift_tendsto hx hr)⟩
    simpa only [LinearIsometryEquiv.norm_map,hy,one_pow] using cdf_top (W 0 r y)

/-- For a norm limit the stated shift is also the exact Hilbert-space action on the input. -/
theorem identify_state (hx : Tendsto x l (𝓝 y)) (hy : y ≠ 0) {z : Kin E}
    (hz : Tendsto (fun i => W 0 (d i) (x i)) l (𝓝 z)) :
    ∃ r : ℝ, Tendsto d l (𝓝 r) ∧ z = W 0 r y := by
  have he : ‖z‖ = ‖y‖ := by
    have hu := hz.norm
    simp only [LinearIsometryEquiv.norm_map] at hu
    exact tendsto_nhds_unique hu hx.norm
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hq : 0 < ‖z‖ ^ 2 := he.symm ▸ hp
  obtain ⟨r,hr,_⟩ := recover hx hy (M := cdf z) (d := d) (cdf_fixed hz)
    ((cdf_bot z).eventually_lt_const hp).exists ((cdf_top z).eventually_const_lt hq).exists
  exact ⟨r,hr,tendsto_nhds_unique hz (shift_tendsto hx hr)⟩

theorem norm_iff_of_ne_zero (hx : Tendsto x l (𝓝 y)) (hy : y ≠ 0) (d : ι → ℝ) :
    (∃ z : Kin E, Tendsto (fun i => W 0 (d i) (x i)) l (𝓝 z)) ↔
    ∃ r : ℝ, Tendsto d l (𝓝 r) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,hr,_⟩ := identify_state hx hy hz
    exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨W 0 r y, shift_tendsto hx hr⟩

theorem norm_iff (hx : Tendsto x l (𝓝 y)) (hy : ‖y‖ = 1) (d : ι → ℝ) :
    (∃ z : Kin E, Tendsto (fun i => W 0 (d i) (x i)) l (𝓝 z)) ↔
    ∃ r : ℝ, Tendsto d l (𝓝 r) :=
  norm_iff_of_ne_zero hx (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) d

/-- Complete classification when the pointwise limit is not assumed to be a
probability law. The two degenerate possibilities are escape to either end. -/
theorem classify {u : ℕ → Kin E} (hu : Tendsto u atTop (𝓝 y)) (hy : y ≠ 0)
    (q : ℕ → ℝ) (F : ℝ → ℝ) :
    (∀ c, Tendsto (fun n => cdf (W 0 (q n) (u n)) c) atTop (𝓝 (F c))) ↔
      (∃ r : ℝ, Tendsto q atTop (𝓝 r) ∧ ∀ c, F c = cdf y (c-r)) ∨
      (Tendsto q atTop atTop ∧ ∀ c, F c = 0) ∨
      (Tendsto q atTop atBot ∧ ∀ c, F c = ‖y‖ ^ 2) := by
  constructor
  · intro hm
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hy)
    by_cases hb : ∃ b, 0 < F b
    · by_cases ha : ∃ a, F a < ‖y‖ ^ 2
      · exact Or.inl (recover hu hy hm ha hb)
      · push_neg at ha
        obtain ⟨t,ht⟩ := ((cdf_bot y).eventually_lt_const hp).exists
        have hd : Tendsto q atTop atBot := by
          refine tendsto_atBot.mpr fun b => ?_
          filter_upwards [(cdf_fixed hu t).eventually_lt (hm (t+b))
            (ht.trans_le (ha (t+b)))] with n hn
          rw [cdf_shift] at hn
          linarith only [(cdf_mono (u n)).reflect_lt hn]
        exact Or.inr (Or.inr ⟨hd,fun c => tendsto_nhds_unique (hm c) (cdf_escape_bot hu hd c)⟩)
    · push_neg at hb
      obtain ⟨t,ht⟩ := ((cdf_top y).eventually_const_lt hp).exists
      have hd : Tendsto q atTop atTop := by
        refine tendsto_atTop.mpr fun b => ?_
        filter_upwards [(hm (t+b)).eventually_lt (cdf_fixed hu t)
          ((hb (t+b)).trans_lt ht)] with n hn
        rw [cdf_shift] at hn
        linarith only [(cdf_mono (u n)).reflect_lt hn]
      exact Or.inr (Or.inl ⟨hd,fun c => tendsto_nhds_unique (hm c) (cdf_escape hu hd c)⟩)
  · rintro (⟨r,hd,he⟩ | ⟨hd,he⟩ | ⟨hd,he⟩) c
    · rw [he c]
      exact cdf_translate hu hd c
    · rw [he c]
      exact cdf_escape hu hd c
    · rw [he c]
      exact cdf_escape_bot hu hd c

#print axioms classify
#print axioms recover
#print axioms cdf_target_iff
#print axioms identify
#print axioms cdf_iff
#print axioms identify_state
#print axioms norm_iff_of_ne_zero
#print axioms norm_iff
end ADM.Gowdy.VolumeUVRigid
