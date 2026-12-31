import SliceWeylCorrectSchedule

/-! # Pointwise recovery on every polynomial duration, for arbitrary input energy. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve.Diagonal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

theorem approximate (v : Space) {b : ℝ} (hb : 0 < b) :
    ∃ (B : ℝ) (u : Space), supported (band B) u ∧ ‖v-u‖ < b := by
  have h : Tendsto (fun s : Finset Occ => ∑ μ ∈ s, Line.component v μ) atTop (𝓝 v) :=
    Line.component_sum v
  obtain ⟨S,hS⟩ := (h.eventually (Metric.ball_mem_nhds v hb)).exists
  refine ⟨∑ μ ∈ S, total μ,∑ μ ∈ S, Line.component v μ,band_iff.mpr ?_,?_⟩
  · intro μ hμ
    have hs : μ ∈ S := by
      by_contra hn
      apply hμ
      simp only [map_sum,lp.coeFn_sum,Finset.sum_apply,Line.component_entry]
      simp [hn]
    exact Finset.single_le_sum (f:=total) (fun _ _ => total_nonneg _) hs
  · rw [← dist_eq_norm,dist_comm]
    exact hS

def deviation (R : ℕ) (t : ℝ) (v : Space) : Space :=
  flow t (reference.seat R v) - Escape.tone (program.fee R) t • reference.seat R (flow t v)

theorem deviation_bound (R : ℕ) (t : ℝ) (v : Space) :
    ‖deviation R t v‖ ≤ 2*‖v‖ := by
  unfold deviation
  refine (norm_sub_le _ _).trans ?_
  rw [Line.flow_norm,norm_smul,Escape.tone,phase_norm,LinearIsometry.norm_map,
    LinearIsometry.norm_map,Line.flow_norm,one_mul,two_mul]

/-- A single sequence, every fixed state, no moment assumption. -/
theorem strong (n : ℕ) (v : Space) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ (budget R)^n → ‖deviation R t v‖ < b := by
  obtain ⟨B,u,hB,hu⟩ := approximate v (show 0 < b/4 by positivity)
  have hc : Tendsto budget atTop atTop := by
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ))).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun R => 1 / (budget R)^1 * ‖u‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hc (a:=(1:ℝ))).mul_const ‖u‖
  filter_upwards [accuracy B n 1,he.eventually (gt_mem_nhds (half_pos hb))] with R hr he' t ht
  have hs : deviation R t v = deviation R t (v-u) + deviation R t u := by
    simp only [deviation,map_sub,smul_sub]
    abel
  rw [hs]
  apply lt_of_le_of_lt (norm_add_le _ _)
  exact lt_of_lt_of_eq (add_lt_add ((deviation_bound R t _).trans_lt
    (by linarith : 2*‖v-u‖ < b/2)) ((hr t ht u hB).trans_lt he')) (by linarith)

#print axioms approximate
#print axioms deviation_bound
#print axioms strong

end Tidal.Fock.Reserve.Diagonal

end ADM.Slice
