import TorusResponseEscape
import LatticeGaugeForce

/-! # Lapse control at an enlarged-chart metric match

The TT perturbation appearing in the coercivity argument may include
constant shear. Nothing in the estimate requires it to have zero mean.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open LatticeShear (Probe shear shear_probe bending unit_norm unit_planar)
open LatticeChart (unitCoord)
open LatticeLift

variable {S : Finset Site} {s c r : ℝ}
open LatticeGauge (strain coercive_add mean_rate mean_residual absorb mean_shift square)
open LatticeShear (force)

variable (u : Chart S s c) (v : LatticeChart.Chart S 0 c)

def metricRate (d : Input S) (N : R) (X : Vec R) :=
  let q₀ := g (u.z d)
  both q₀.q (N • q₀.velocity (u.W d) (minimal (3*c^2/16))) + lie chart X q₀.q

def Matches (d : Input S) (N : R) (X : Vec R) : Prop :=
  ∃ w : Input S, w.1 = 1 ∧ metricRate u d N X = u.tangent d w

private theorem rearrange {p : LatticeChart.Coord S} {N : R} {X : Vec R}
    (hu : Inside s u.t (embed ((0,0,p) : LatticeChart.Input S)))
    (hv : LatticeChart.Inside 0 v.t ((0,0,p) : LatticeChart.Input S))
    (hm : Matches u (embed (0,0,p)) N X) :
    ∃ T : Tensor R, Transverse T ∧
      ((c/2 : ℝ) • (N - (-4/c : ℝ) • (1:R))) • delta - strain X + T =
      N • LatticeGauge.residual (v.P (0,0,p)) := by
  obtain ⟨w,hw,he⟩ := hm
  have hr : metricRate u (embed (0,0,p)) N X = LatticeGauge.qdot v (0,0,p) N X := by
    simp only [metricRate,LatticeGauge.qdot,u.z_embed v hu hv,u.W_embed v hu hv]
  refine ⟨field w.2.1,field_trig _,?_⟩
  rw [hr,LatticeGauge.flat_rate v hv,Chart.tangent,hw,u.physical_metric hu] at he
  change _ = Real.exp (2 * (0:ℝ)) • field w.2.1 +
    (2*1:ℝ) • Real.exp (2 * (0:ℝ)) • (delta + field (0 : Coord S)) at he
  rw [field_zero,add_zero] at he
  funext i j
  apply eval_ext
  intro x
  have e := congrArg (fun A : Tensor R => eval x (A i j)) he
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,map_add,map_sub,
    map_smul,map_mul,map_one,mul_zero,Real.exp_zero,mul_one,one_mul] at e ⊢
  have hc := u.branch
  field_simp
  linear_combination -2 * e

private theorem relative (i : ↥S) (b : Fin 2) (t : ℝ) {M : ℝ} (hM : 0 < M)
    (hA : ∀ x j k, |eval x (v.velocity 0 0 (unitCoord i b) t j k)| ≤ M)
    (hu : Inside s u.t (start 0 i b t))
    (hv : LatticeChart.Inside 0 v.t ((0,0,t • unitCoord i b) : LatticeChart.Input S))
    {N : R} {X : Vec R} (hm : Matches u (start 0 i b t) N X) :
    avg ((N - (-4/c : ℝ) • (1:R))^2) ≤
      (225 * M^2 * t^2 / (c/2)^2) * avg (N^2) := by
  obtain ⟨T,hT,he⟩ := rearrange u v (p := t • unitCoord i b) hu hv hm
  have x := coercive_add hT X ((c/2:ℝ) • (N - (-4/c:ℝ) • (1:R)))
  rw [he,LatticeShear.factor_P,mean_rate] at x
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_ne_zero (div_ne_zero u.branch (by norm_num))),
    mul_comm _ ((c/2)^2)]
  exact x.trans (mean_residual hM hA N t)

theorem lapse_limit (h : Inside s u.t ((0,0,0) : Input S)) (i : ↥S) (b : Fin 2)
    (N : ℝ → R) (X : ℝ → Vec R)
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      Matches u (start 0 i b t) (N t) (X t) ∨ N t = (-4/c : ℝ) • (1:R)) :
    Tendsto (fun t => avg ((N t - (-4/c : ℝ) • (1:R))^2)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨w⟩ := LatticeChart.chart_exists S 0 u.branch
  obtain ⟨M,hM,hA⟩ := LatticeShear.velocity_bound w (unitCoord i b)
  let B : ℝ := 225 * M^2 / (c/2)^2
  have hb : 0 ≤ B := by unfold B; positivity
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), B*t^2 < 1/4 :=
    (show Continuous (fun t : ℝ => B*t^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have ht : Tendsto (fun t : ℝ => 4*B*(-4/c)^2*t^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => 4*B*(-4/c)^2*t^2) by fun_prop).continuousAt
      (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => square _) ?_
  filter_upwards [hm,mem_nhdsWithin_of_mem_nhds hA,mem_nhdsWithin_of_mem_nhds hs,
    mem_nhdsWithin_of_mem_nhds ((start_tendsto 0 i b).eventually h.nhds),
    mem_nhdsWithin_of_mem_nhds (LatticeShear.small_ray w (unitCoord i b))]
    with t hm ha ht hu hw
  rcases hm with hm|hn
  · have q := relative u w i b t hM ha hu hw hm
    rw [mul_div_right_comm] at q
    have e : (225*M^2 / (c/2)^2) = B := rfl
    rw [e] at q
    have he := absorb ht (square _) (q.trans (mul_le_mul_of_nonneg_left
      (mean_shift (-4/c) (N t)) (by positivity)))
    linarith
  · rw [hn,sub_self,zero_pow (by decide : 2 ≠ 0),map_zero]
    positivity

#print axioms lapse_limit
end ADM.Quantum.TorusModuli.Response
