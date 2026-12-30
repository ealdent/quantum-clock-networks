import LatticeGaugeScale

/-! # A stationary trace at the kinetic slice forces the lapse to vanish -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


open LatticeShear
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)
variable {p : Coord S} {N : R} {X : Vec R} {v : Input S}

theorem zero_estimate (h : Inside 0 u.t ((0,0,p) : Input S)) (hv : v.1 = 0)
    (he : qdot u (0,0,p) N X = u.tangent (0,0,p) v) :
    (c/2)^2 * avg (N^2) ≤ avg (pair (N • residual (u.P (0,0,p)))
      (N • residual (u.P (0,0,p)))) := by
  have eq : ((c/2:ℝ) • N) • delta - strain X + field v.2.1 =
      N • residual (u.P (0,0,p)) := by
    rw [flat_rate u h,LatticeChart.Chart.tangent,hv] at he
    funext i j
    apply eval_ext
    intro x
    have e := congrArg (fun A : Tensor R => eval x (A i j)) he
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,map_add,map_sub,
      map_smul,map_mul,mul_zero,zero_mul,Real.exp_zero,one_mul] at e ⊢
    linear_combination -e
  have b := coercive_add (field_trig v.2.1) X ((c/2 : ℝ) • N)
  rwa [eq,mean_rate] at b

theorem stationary (p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ N X v, v.1 = 0 →
      qdot u (0,0,t • p) N X = u.tangent (0,0,t • p) v → N = 0 := by
  obtain ⟨M,hM,hA⟩ := velocity_bound u p
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), 225*M^2*t^2 < (c/2)^2 :=
    (show Continuous (fun t : ℝ => 225*M^2*t^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using sq_pos_of_ne_zero (div_ne_zero u.branch (by norm_num : (2:ℝ) ≠ 0))))
  filter_upwards [hs,hA,small_ray u p] with t hs ha ht N X v hv he
  have b := zero_estimate u ht hv he
  rw [factor_P] at b
  have e := b.trans (mean_residual hM ha N t)
  apply avg_square
  rw [← sq]
  exact le_antisymm (le_of_not_gt fun h => (not_lt.mpr e) (mul_lt_mul_of_pos_right hs h))
    (square N)

#print axioms zero_estimate
#print axioms stationary

end ADM.Quantum.LatticeGauge
