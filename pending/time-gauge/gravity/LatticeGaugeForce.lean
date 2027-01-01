import LatticeGaugeLapse
import LatticeShearObstruction

/-! # An unavoidable homogeneous momentum force for arbitrary lapse and shift -/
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

/-- No regularity in the ray parameter is required for the lapse and shift. -/
theorem lapse_limit (p : Coord S) (N : ℝ → R) (X : ℝ → Vec R)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), Matches u (t • p) (N t) (X t) ∨ N t = (-4/c:ℝ) • (1:R)) :
    Tendsto (fun t => avg ((N t - (-4/c:ℝ) • (1:R))^2)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,he⟩ := uniform u p
  have ht : Tendsto (fun t : ℝ => C*t^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => C*t^2) by fun_prop).continuousAt
      (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => square _) ?_
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds he] with t hx hb
  rcases hx with hm|hn
  · exact hb _ _ hm
  · rw [hn,sub_self,zero_pow (by decide : 2 ≠ 0),map_zero]
    exact mul_nonneg hC (sq_nonneg _)

theorem pressure (i : ↥S) (b : Fin 2) (N : ℝ → R) (X : ℝ → Vec R)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), Matches u (t • unitCoord i b) (N t) (X t)) :
    Tendsto (fun t => response u i.val.1.val (unitCoord i b) t (N t) (X t) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (8/c)) := by
  rw [show 8/c = -2 * (-4/c) by ring]
  exact force_limit u i b N X (lapse_limit u _ N X (h.mono fun _ ht => Or.inl ht))

#print axioms lapse_limit
#print axioms pressure

end ADM.Quantum.LatticeGauge
