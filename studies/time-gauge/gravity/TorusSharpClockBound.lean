import TorusSharpClockBase

/-! # Uniform force control on the weakened compact domain -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken weaken_apply shearUnit)
open TorusAtlas.Clip (Window Labels Slots data data_mem data_cont rawQ rawP rawQ_cont rawP_cont
  time time_cont time_mem compactSet compact mem_compactSet single)
open AntiWick.Infinite.Packet.Chart (rawQ_scale rawP_scale)
open Osgood (Detector TimeContinuous axis clockK rawDirection raw_axis rawState
  clipSingle single_clip_smooth shearX shearP)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s : ℝ} {u : Atlas s c}

namespace Clock

/-- The weak Hamiltonian differentiates with bounded norm on the entire box. -/
theorem linear_cap (w : Window u a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ compactSet s a, ‖linear u y‖ ≤ K := by
  obtain ⟨K,h⟩ := (compact s a).exists_bound_of_continuousOn (f:=linear u) (linear_cont w)
  exact ⟨|K|,abs_nonneg _,fun y hy => (h y hy).trans (le_abs_self _)⟩

/-- The shear-slot tangent costs at most a constant times its complex direction.
All frame widths and all spectator labels are allowed. -/
theorem direction_cap (ρ : TorusQuantum.Width) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ScaleTT.Frame) (i : Fin 5) (v : ℂ) (z : Labels),
      ‖rawDirection β ρ a z (mode i) v‖ ≤ K * ‖v‖ := by
  obtain ⟨J,hJ,_,hj⟩ := Osgood.clip_derivative_cap ha
  let S := ∑ i, ‖shearUnit i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M := max ‖shearX ρ‖ ‖shearP ρ‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨M * (J*S),by positivity,?_⟩
  intro β i v z
  have hm (T : ℂ →L[ℝ] ℝ) (ht : ‖T‖ ≤ M) (x : Slots) :
      ‖T v • clipSingle a x i‖ ≤ M * (J*S) * ‖v‖ := by
    have hs : ‖shearUnit i‖ ≤ S :=
      Finset.single_le_sum (f:=fun j => ‖shearUnit j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    rw [clipSingle,norm_smul,norm_smul]
    exact (mul_le_mul (T.le_of_opNorm_le ht v)
      (mul_le_mul (hj _) hs (norm_nonneg _) hJ.le)
      (by positivity) (by positivity)).trans (le_of_eq (by ring))
  simp only [rawDirection,mode]
  rw [Prod.norm_def,norm_zero,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨by positivity,hm _ (le_max_left _ _) _,hm _ (le_max_right _ _) _⟩

theorem response_cap (ρ : TorusQuantum.Width) (w : Window u a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ScaleTT.Frame) (i : Fin 5) (v : ℂ) (t : ℝ) (z : Labels),
      |response β ρ w i v t z| ≤ C * ‖v‖ := by
  obtain ⟨M,hM,hm⟩ := linear_cap w
  obtain ⟨K,hK,hk⟩ := direction_cap ρ w.pos
  refine ⟨M*K,mul_nonneg hM hK,fun β i v t z => ?_⟩
  rw [response,← Real.norm_eq_abs,mul_assoc]
  exact ((linear u _).le_of_opNorm_le (hm _ (point_mem β ρ w t z)) _).trans
    (mul_le_mul_of_nonneg_left (hk β i v z) hM)

/-- Uniform in the sample z, including all infinitely many unclipped spectator coordinates. -/
theorem response_time (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Fin 5) (v : ℂ) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 t, ∀ z, |response β ρ w i v r z - response β ρ w i v t z| < ε := by
  obtain ⟨K,hK,hk⟩ := direction_cap ρ w.pos
  have hp : 0 < K * ‖v‖ + 1 := by positivity
  obtain ⟨δ,hδ,hδ'⟩ := (Metric.uniformContinuousOn_iff (f:=linear u) (s:=compactSet s a)).mp
    ((compact s a).uniformContinuousOn_of_continuous (f:=linear u) (linear_cont w))
      (ε / (K * ‖v‖ + 1)) (div_pos he hp)
  have ht : Continuous (fun x => time s a (s+x)) :=
    (time_cont s a).comp (continuous_const.add continuous_id)
  filter_upwards [ht.continuousAt.eventually (Metric.ball_mem_nhds (time s a (s+t)) hδ)] with r hr z
  have hl := hδ' _ (point_mem β ρ w r z) _ (point_mem β ρ w t z)
    ((point_dist β ρ w r t z).trans_lt hr)
  let D := linear u (weaken (point β ρ w r z)) - linear u (weaken (point β ρ w t z))
  have hd : ‖D‖ < ε / (K * ‖v‖ + 1) :=
    (dist_eq_norm (linear u (weaken (point β ρ w r z)))
      (linear u (weaken (point β ρ w t z)))).symm.trans_lt hl
  rw [response,response,← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs]
  refine (D.le_opNorm (rawDirection β ρ a z (mode i) v)).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left ((hk β i v z).trans
    (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp hd)

#print axioms direction_cap
#print axioms response_cap
#print axioms response_time

end Clock
end ADM.Quantum.Sharp.Free
