import TorusMotionCurvatureAtlas
import TorusMotionFields

/-! # Uniform curvature estimates and same-wave differences near the atlas centre -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Filter
open scoped Topology
open TorusAtlas (Atlas)
open TorusAtlas.Local (JointAt)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c : ℝ}

private theorem field_near {F : Input → R} {ε : ℝ} (h : JointAt (center s) F) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, |eval x (F d - F (center s))| ≤ ε := by
  obtain ⟨K, _, hk⟩ := field_lip h
  have hp : Tendsto (fun d : Input => (d, center s)) (𝓝 (center s))
      (𝓝 (center s, center s)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hn : Tendsto (fun d : Input => K * ‖d - center s‖) (𝓝 (center s)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (show Continuous (fun d : Input => K * ‖d - center s‖) by fun_prop).tendsto (center s)
  filter_upwards [hp.eventually hk, hn.eventually (gt_mem_nhds he)] with d hd hb x
  exact (hd x).trans (le_of_lt hb)

private theorem slices (u : Atlas s c) : ∀ᶠ d in 𝓝 (center s), Curvature.Slice u d := by
  have ha := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    field_near (joint_q u i j) (by norm_num : (0:ℝ) < 1 / 256000)
  have hb := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => field_near ((joint_q u i j).d k) one_pos
  filter_upwards [u.near, ha, hb] with d hd h₁ h₂
  refine ⟨hd, fun x i j => ?_, fun x i j k => ?_⟩
  · simpa only [q_center u, Pi.sub_apply] using h₁ i j x
  · have he : chart.d k ((delta : Tensor R) i j) = 0 :=
      congrFun (congrFun (dT_delta (C := chart) k) i) j
    simpa only [q_center u, he, sub_zero] using h₂ i j k x

/-- The sign and the two factors in the action estimate refer to the
normalized metric. The final bound is uniform over all mean-free tests. -/
theorem curvature (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in 𝓝 (center s),
      G (waveQ d)^2 / 8 ≤ -EinsteinVertex.action (u.core d) ∧
      -EinsteinVertex.action (u.core d) ≤ G (waveQ d)^2 / 2 ∧
      L (rho (u.core d)) ≤ C * H2 (waveQ d) ∧
      ∀ f : R, avg f = 0 →
        |avg (f * rho (u.core d))| ≤ C * G (waveQ d) * W (grad chart f) :=
  ⟨1263600, by norm_num, (slices u).mono fun _ h => h.estimates⟩

#print axioms curvature

private theorem matrix_lip {A : Input → Tensor R}
    (h : ∀ i j, JointAt (center s) (fun d => A d i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s, center s), ∀ x,
      Cap x (A p.1 - A p.2) (K * ‖p.1 - p.2‖) := by
  choose K hK hk using fun i j => field_lip (h i j)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a : I × I => K a.1 a.2) Finset.univ_nonempty
  refine ⟨K a.1 a.2, hK _ _, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hk i))] with p hp x i j
  exact (hp i j x).trans
    (mul_le_mul_of_nonneg_right (ha (i,j) (Finset.mem_univ _)) (norm_nonneg _))

/-- Simultaneous Lipschitz estimates on each fibre of `waveQ`. The
constants are uniform for all such pairs in the product neighborhood. -/
theorem curvature_diff (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s, center s), waveQ p.1 = waveQ p.2 →
      |EinsteinVertex.action (u.core p.1) - EinsteinVertex.action (u.core p.2)| ≤
        C * ‖p.1 - p.2‖ * G (waveQ p.1)^2 ∧
      L (rho (u.core p.1) - rho (u.core p.2)) ≤ C * ‖p.1 - p.2‖ * H2 (waveQ p.1) := by
  obtain ⟨B, hB, hb⟩ := matrix_lip (A := fun d => (g (u.core d)).b)
    (joint_b u)
  obtain ⟨D, _, hd⟩ := matrix_lip (A := fun d => (g (u.core d)).dens)
    (fun i j => (joint_v u).mul (joint_b u i j))
  have hk : 0 < max B D := lt_max_of_lt_left hB
  have h₁ : ∀ᶠ p in 𝓝 (center s, center s), Curvature.Slice u p.1 :=
    continuousAt_fst.eventually (slices u)
  have h₂ : ∀ᶠ p in 𝓝 (center s, center s), Curvature.Slice u p.2 :=
    continuousAt_snd.eventually (slices u)
  refine ⟨1263600 * max B D, mul_pos (by norm_num) hk, ?_⟩
  filter_upwards [h₁, h₂, hb, hd] with p hp hq hpq hpd hw
  have he := hp.difference hq hw (mul_nonneg hk.le (norm_nonneg (p.1 - p.2)))
    (fun x => (hpq x).le (mul_le_mul_of_nonneg_right (le_max_left B D) (norm_nonneg _)))
    (fun x => (hpd x).le (mul_le_mul_of_nonneg_right (le_max_right B D) (norm_nonneg _)))
  simpa only [mul_assoc] using he

#print axioms curvature_diff
end ADM.Quantum.Motion
