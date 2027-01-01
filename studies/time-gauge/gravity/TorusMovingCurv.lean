import TorusMovingCurvMean

/-! # Integrated Bregman estimates for the normalized scalar curvature

The reference is an arbitrary strong atlas input near the centre. In
particular its metric, its lapse and the first derivatives of both may
depend on position. No neutrality or support assumptions are needed.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Curv
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball Gauge frame)
open EinsteinVertex (gradient raised)
open Taylor (point)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c : ℝ} {u : Atlas s c} {d z : Input}

/-- The deviation from the principal quadratic term is linear in the
strong distance of the reference to the centre and quadratic in H¹. -/
theorem gap_error (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s,center s),
      |gap b p.1 p.2 - TorusStaticCurv.coeff (u.core p.1) (X p.1 p.2)| ≤
        C * ‖p.2-center s‖ * H1 (X p.1 p.2)^2 := by
  obtain ⟨K,r,hK,hr,hF⟩ := Taylor.gap_lip F_center
  obtain ⟨D,hD,hL⟩ := jet_lip b
  have ht : Tendsto (fun p : Input × Input => (p.2,center s))
      (𝓝 (center s,center s)) (𝓝 (center s,center s)) :=
    (continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [continuousAt_fst.eventually u.near,continuousAt_snd.eventually u.near,
    continuousAt_snd.eventually (jet_near b hr),step_small b hr,ht.eventually hL]
    with p hd hz hp hs hl
  rw [gap_eq b hz,← avg_leading,← map_sub]
  apply avg_step (by positivity)
  intro x
  rw [map_sub,eval_remainder b hd hz,eval_leading hd hz]
  obtain ⟨ha,hb⟩ := base_dist b p.2 x
  refine (hF _ _ _ (hp x) (ha.trans_lt (hp x)) (hs x)).trans ?_
  have hx : ‖jet b p.2 x - origin‖ ≤ D * ‖p.2-center s‖ := by
    rw [← jet_center b x]
    exact hl x
  rw [mul_assoc K D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb.trans hx) hK.le) (sq_nonneg _)

/-- Uniform two-sided signed estimate. The constant shears are included
in the H¹ error even when the principal term is zero. -/
theorem bounds (b : Gauge u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (center s,center s),
      G (X p.1 p.2)^2 / 8 - ε * H1 (X p.1 p.2)^2 ≤ -gap b p.1 p.2 ∧
      -gap b p.1 p.2 ≤ G (X p.1 p.2)^2 / 2 + ε * H1 (X p.1 p.2)^2 := by
  obtain ⟨C,_,hc⟩ := gap_error b
  have ht : Tendsto (fun p : Input × Input => C * ‖p.2-center s‖)
      (𝓝 (center s,center s)) (𝓝 0) := by
    simpa using (show Continuous (fun p : Input × Input => C * ‖p.2-center s‖) by
      fun_prop).tendsto (center s,center s)
  filter_upwards [hc,ht.eventually (gt_mem_nhds hε),
    continuousAt_fst.eventually (q_small u (by norm_num : (0:ℝ) < 1/256000))] with p h h' hq
  obtain ⟨hl,hu⟩ := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right (le_of_lt h') (sq_nonneg _)))
  obtain ⟨h₁,h₂⟩ := TorusStaticCurv.bounds_of_metric (X_free p.1 p.2) hq
  rw [G_sq]
  constructor <;> linarith only [hl,hu,h₁,h₂]

/-- With equal free position displacement the entire change is controlled
by motion of the reference. In particular no division by a distance or
a displacement is involved. -/
theorem gap_lip_ref (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 ((center s,center s),(center s,center s)),
      X p.1.1 p.1.2 = X p.2.1 p.2.2 →
      |gap b p.1.1 p.1.2 - gap b p.2.1 p.2.2| ≤
        C * ‖p.1.2-p.2.2‖ * H1 (X p.1.1 p.1.2)^2 := by
  obtain ⟨K,r,hK,hr,hF⟩ := Taylor.gap_lip F_center
  obtain ⟨D,hD,hL⟩ := jet_lip b
  have ht : Tendsto (fun p : (Input × Input) × (Input × Input) => (p.1.2,p.2.2))
      (𝓝 ((center s,center s),(center s,center s))) (𝓝 (center s,center s)) :=
    (show Continuous (fun p : (Input × Input) × (Input × Input) => (p.1.2,p.2.2))
      by fun_prop).tendsto _
  have ha : ∀ᶠ p in 𝓝 (center s,center s), Ball s u.t p.1 ∧ Ball s u.t p.2 ∧
      ∀ x, ‖jet b p.2 x - origin‖ < r := by
    filter_upwards [continuousAt_fst.eventually u.near,continuousAt_snd.eventually u.near,
      continuousAt_snd.eventually (jet_near b hr)] with p hd hz h
    exact ⟨hd,hz,h⟩
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [continuousAt_fst.eventually ha,continuousAt_snd.eventually ha,
    continuousAt_fst.eventually (step_small b hr),ht.eventually hL] with p h₁ h₂ hs hl he
  rw [gap_eq b h₁.2.1,gap_eq b h₂.2.1,← map_sub]
  apply avg_step (by positivity)
  intro x
  rw [map_sub,eval_remainder b h₁.1 h₁.2.1,eval_remainder b h₂.1 h₂.2.1,← he]
  refine (hF _ _ _ (h₁.2.2 x) (h₂.2.2 x) (hs x)).trans ?_
  rw [mul_assoc K D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl x) hK.le) (sq_nonneg _)

theorem gap_lip (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 ((center s,center s),(center s,center s)),
      X p.1.1 p.1.2 = X p.2.1 p.2.2 →
      |gap b p.1.1 p.1.2 - gap b p.2.1 p.2.2| ≤
        C * (‖p.1.1-p.2.1‖+‖p.1.2-p.2.2‖) * H1 (X p.1.1 p.1.2)^2 := by
  obtain ⟨C,hC,h⟩ := gap_lip_ref b
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp he
  exact (hp he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hC.le) (sq_nonneg _))

#print axioms gap_error
#print axioms bounds
#print axioms gap_lip_ref
#print axioms gap_lip
end ADM.Quantum.Motion.Moving.Curv
