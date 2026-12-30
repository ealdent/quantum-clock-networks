import LatticeGaugeMetric
import LatticeGaugeControl

/-! # The metric equation fixes the limiting lapse without a regularity ansatz -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)

theorem relative (p : Coord S) (t : ℝ) {M : ℝ} (hM : 0 < M)
    (hA : ∀ x i j, |eval x (u.velocity 0 0 p t i j)| ≤ M)
    (h : Inside 0 u.t ((0,0,t • p) : Input S))
    {N : R} {X : Vec R} (hm : Matches u (t • p) N X) :
    avg ((N - (-4/c : ℝ) • (1:R))^2) ≤
      (225 * M^2 * t^2 / (c/2)^2) * avg (N^2) := by
  obtain ⟨T,hT,he⟩ := rearrange u h hm
  have x := coercive_add hT X ((c/2:ℝ) • (N - (-4/c:ℝ) • (1:R)))
  rw [he,LatticeShear.factor_P,mean_rate] at x
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_ne_zero (div_ne_zero u.branch (by norm_num))),mul_comm _ ((c/2)^2)]
  exact x.trans (mean_residual hM hA N t)

theorem uniform (p : Coord S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ N X, Matches u (t • p) N X →
      avg ((N - (-4/c : ℝ) • (1:R))^2) ≤ C*t^2 := by
  obtain ⟨M,hM,hA⟩ := LatticeShear.velocity_bound u p
  let B : ℝ := 225 * M^2 / (c/2)^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨4*B*(-4/c)^2,by positivity,?_⟩
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), B*t^2 < 1/4 :=
    (show Continuous (fun t : ℝ => B*t^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hA,LatticeShear.small_ray u p,hs] with t ha ht hs N X hm
  have q := relative u p t hM ha ht hm
  rw [mul_div_right_comm] at q
  have he : (225*M^2 / (c/2)^2) = B := rfl
  rw [he] at q
  have h := absorb hs (square _) (q.trans (mul_le_mul_of_nonneg_left
    (mean_shift (-4/c) N) (by positivity)))
  linarith

#print axioms relative
#print axioms uniform

end ADM.Quantum.LatticeGauge
