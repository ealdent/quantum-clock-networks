import SplitOrbitLoopRepeat

/-! # An infinitesimal test without repeating the proposed normal loop -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit.Loop
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Asymptotics
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

private theorem profile_steps_le (a : ℝ) (v : H) (m : ℕ) :
    dist (profile (U ((m : ℝ) * a) v)) (profile v) ≤
      (m : ℝ) * dist (profile (U a v)) (profile v) := by
  induction m with
  | zero => simp [U_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, add_comm ((m : ℝ) * a), U_add]
    apply (dist_triangle _ (profile (U a v)) _).trans
    rw [profile_dist_U]
    exact add_le_add ih le_rfl

private theorem mesh_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => (⌊t / ε^2⌋₊ : ℝ) * ε^2) (𝓝[≠] 0) (𝓝 t) := by
  have hs : Tendsto (fun ε : ℝ => ε^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id.pow 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h : Tendsto (fun ε : ℝ => t - (⌊t / ε^2⌋₊ : ℝ) * ε^2) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [eventually_mem_nhdsWithin] with ε he
      have hp := sq_pos_of_ne_zero (show ε ≠ 0 from he)
      exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht.le hp.le)))
    · filter_upwards [eventually_mem_nhdsWithin] with ε he
      have hp := sq_pos_of_ne_zero (show ε ≠ 0 from he)
      have hx := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t / ε^2))
      rw [add_mul, one_mul] at hx
      exact sub_le_iff_le_add'.mpr hx.le
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := t)).sub h

/-- Telescope only the known one-parameter boost group. Strong continuity
fills the remaining interval of length less than ε². -/
theorem profile_displacement_floor {t : ℝ} (ht : 0 < t) (v : H) {c : ℝ}
    (hc : c < dist (profile (U t v)) (profile v) / t) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, c < dist (profile (U (ε^2) v)) (profile v) / ε^2 := by
  have hu := (profile_continuous.tendsto _).comp ((U_strong v).tendsto t)
  have hd := (hu.comp (mesh_limit ht)).dist (tendsto_const_nhds (x := profile v))
  filter_upwards [hd.eventually (lt_mem_nhds ((lt_div_iff₀ ht).mp hc)), eventually_mem_nhdsWithin]
    with ε hh he
  have hp := sq_pos_of_ne_zero (show ε ≠ 0 from he)
  apply (mul_lt_mul_iff_of_pos_right ht).mp
  calc
    c * t < dist (profile (U ((⌊t / ε^2⌋₊ : ℝ) * ε^2) v)) (profile v) := hh
    _ ≤ (⌊t / ε^2⌋₊ : ℝ) * dist (profile (U (ε^2) v)) (profile v) := profile_steps_le _ _ _
    _ ≤ t / ε^2 * dist (profile (U (ε^2) v)) (profile v) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht.le hp.le)) dist_nonneg
    _ = dist (profile (U (ε^2) v)) (profile v) / ε^2 * t := by ring

def localGap (A B : ℝ → Pulse) (f g : TorusSpace.R) (v : H) (ε : ℝ) : ℝ :=
  gap (A ε) (B ε) (ε • f) (ε • g) v

def profileMiss (A B : ℝ → Pulse) (v : H) (ε : ℝ) : ℝ :=
  dist (profile (loop (A ε) (B ε) v)) (profile (U (ε^2) v))

/-- The discrepancy of a single loop, even tested only on its output
profile, and the four pulse errors cannot all be below the quadratic scale. -/
theorem local_floor (A B : ℝ → Pulse) (f g : TorusSpace.R) (v : H)
    {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : c < dist (profile (U t v)) (profile v) / t) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, c < (profileMiss A B v ε + localGap A B f g v ε) / ε^2 := by
  filter_upwards [profile_displacement_floor ht v hc] with ε he
  refine lt_of_lt_of_le he (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  exact (dist_triangle_left _ _ (profile (loop (A ε) (B ε) v))).trans
    (add_le_add le_rfl ((profile_le _ _).trans (loop_le _ _ _ _ _)))

theorem local_profile_zero {A B : ℝ → Pulse} {f g : TorusSpace.R} {v : H}
    (hR : localGap A B f g v =o[𝓝[≠] 0] (fun ε : ℝ => ε^2))
    (hU : profileMiss A B v =o[𝓝[≠] 0] (fun ε : ℝ => ε^2)) : v = 0 := by
  by_contra hv
  have hp := div_pos (profile_dist_pos one_ne_zero hv) (zero_lt_one' ℝ)
  have he := local_floor A B f g v zero_lt_one (half_lt_self hp)
  have hl := (hU.add hR).tendsto_div_nhds_zero
  obtain ⟨ε, h₁, h₂⟩ := (he.and (hl.eventually (gt_mem_nhds (half_pos hp)))).exists
  exact (not_lt_of_ge h₁.le) h₂

/-- A second-order vector approximation to the spatial pulse on a single
state requires a second-order cost in the Gaussian clock tests there. -/
theorem local_zero {A B : ℝ → Pulse} {f g : TorusSpace.R} {v : H}
    (hR : localGap A B f g v =o[𝓝[≠] 0] (fun ε : ℝ => ε^2))
    (hU : (fun ε : ℝ => dist (loop (A ε) (B ε) v) (U (ε^2) v))
      =o[𝓝[≠] 0] (fun ε => ε^2)) : v = 0 := by
  apply local_profile_zero hR
  refine (Asymptotics.isBigO_of_le _ ?_).trans_isLittleO hU
  intro ε
  simp only [profileMiss, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact profile_le _ _

#print axioms profile_displacement_floor
#print axioms localGap
#print axioms profileMiss
#print axioms local_floor
#print axioms local_profile_zero
#print axioms local_zero

end ADM.Split.Finite.GNS.Orbit.Loop
