import SliceWeylUniformCover

/-! # Even a discontinuous scalar can be frozen on a shorter test interval. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Thermal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

variable {J : Space →ₗᵢ[ℂ] Space} {l r b a : ℝ} {c z : ℂ}

theorem scalar_bound (t : ℝ) (ht : t ∈ tests J b z) : ‖z‖ ≤ b+1 := by
  have h0 : ¬ HasZero 0 := by simp [HasZero]
  let v := J (Line.atom 0 h0)
  have hu : ‖v‖ = 1 := by unfold v; rw [J.norm_map,atom_norm]
  have hh : ‖flow t v - (z * Escape.tone (total 0) t) • v‖ ≤ b := ht 0 h0
  have h := norm_sub_norm_le ((z * Escape.tone (total 0) t) • v) (flow t v)
  rw [norm_smul,norm_mul,Escape.tone,phase_norm,Line.flow_norm,hu,mul_one,mul_one,
    norm_sub_rev] at h
  exact (sub_le_iff_le_add.mp (h.trans hh))

theorem shift_tests {t : ℝ} (ht : t ∈ tests J b z) : t ∈ tests J (b+dist z c) c := by
  intro μ hm
  let v := J (Line.atom μ hm)
  have hu : ‖v‖ = 1 := by unfold v; rw [J.norm_map,atom_norm]
  let p := Escape.tone (total μ) t
  refine (norm_sub_le_norm_sub_add_norm_sub (flow t v) ((z*p) • v) ((c*p) • v)).trans
    (add_le_add (ht μ hm) ?_)
  rw [← sub_smul,norm_smul,← sub_mul,norm_mul,hu,dist_eq_norm]
  simp [p,Escape.tone,phase_norm]

theorem compact_patch (hl : l < r) {z : ℝ → ℂ} (hz : ∀ t ∈ Icc l r, a ≤ ‖z t‖)
    (h : ∀ t ∈ Icc l r, t ∈ tests J b (z t)) {e : ℝ} (he : 0 < e) :
    ∃ c : ℂ, a ≤ ‖c‖ ∧ ∃ u w : ℝ, u < w ∧ Icc u w ⊆ tests J (b+e) c := by
  let K := Metric.closedBall (0:ℂ) (b+1) ∩ {x : ℂ | a ≤ ‖x‖}
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨s,hsk,hs,hcover⟩ := finite_cover_balls_of_compact hk he
  have hh : ∀ t ∈ Icc l r, ∃ c ∈ hs.toFinset, t ∈ tests J (b+e) c := by
    intro t ht
    have hm : z t ∈ K := ⟨by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact scalar_bound t (h t ht),hz t ht⟩
    obtain ⟨c,hc,hb⟩ := Set.mem_iUnion₂.mp (hcover hm)
    refine ⟨c,hs.mem_toFinset.mpr hc,?_⟩
    intro μ hμ
    exact (shift_tests (c:=c) (h t ht) μ hμ).trans
      (add_le_add_left (Metric.mem_ball.mp hb).le _)
  obtain ⟨c,hc,hc'⟩ := interval hs.toFinset _ (tests_closed J (b+e)) hl hh
  exact ⟨c,(hsk (hs.mem_toFinset.mp hc)).2,hc'⟩

#print axioms scalar_bound
#print axioms shift_tests
#print axioms compact_patch

end Tidal.Fock.Thermal

end ADM.Slice
