import TorusOrbitEnergyCenter

/-! # Every fixed physical vector localizes at zero without a particle moment -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Initialized Localized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open scoped InnerProductSpace

/-- Only strong convergence and normalization are needed at the center.
In particular there need be no finite expected occupation in any mode. -/
theorem center_localized {v : ↥neutral}
    (hψ : ∀ h > 0, ‖ψ h‖ = 1) (hp : Tendsto ψ (𝓝[>] 0) (𝓝 v)) :
    Localized 0 ψ := by
  classical
  refine ⟨hψ,?_⟩
  intro U hU η hη
  obtain ⟨V,hV,hopen,hv⟩ := mem_nhds_iff.mp hU
  let f (h : ℝ) (z : Labels) : ℝ := if Real.sqrt h • z ∈ V then 0 else 1
  have hf (h : ℝ) : Measurable (f h) := by
    have hh : Continuous (fun z : Labels => Real.sqrt h • z) :=
      continuous_const.smul continuous_id
    exact Measurable.ite (hopen.measurableSet.preimage hh.measurable)
      measurable_const measurable_const
  have hb (h : ℝ) (z : Labels) : |f h z| ≤ 1 := by
    unfold f
    split <;> norm_num
  let A (h : ℝ) := operator (f h) (hf h) (hb h)
  have hl (z : Labels) : Tendsto (fun h => f h z) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ => Real.sqrt h • z) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).smul (tendsto_const_nhds (x:=z)))
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (hopen.mem_nhds hv)] with h hh
    unfold f
    rw [if_pos (show Real.sqrt h • z ∈ V from hh)]
  have hv₀ : Tendsto (fun h => A h v.val) (𝓝[>] 0) (𝓝 0) := by
    have hs := operator_strong (l:=𝓝[>] 0) f hf hb (fun _ => 0) measurable_const
      (D:=|(0:ℝ)|) (fun _ => le_rfl) (K:=1)
      (Eventually.of_forall fun h => Eventually.of_forall fun z => by simpa using hb h z)
      (Eventually.of_forall hl) v.val
    rw [operator_const,Complex.ofReal_zero,zero_smul] at hs
    exact hs
  have hs : Tendsto (fun h => A h ((ψ h).val - v.val)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h => ‖ψ h - v‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hp.sub (tendsto_const_nhds (x:=v))).norm
    refine squeeze_zero_norm (fun h => ?_) ht
    exact ((A h).le_of_opNorm_le (operator_norm (f h) (hf h) (hb h)) _).trans_eq
      (one_mul _)
  have ha : Tendsto (fun h => A h (ψ h).val) (𝓝[>] 0) (𝓝 0) := by
    simpa only [map_sub,sub_add_cancel,zero_add] using hs.add hv₀
  filter_upwards [self_mem_nhdsWithin,ha.norm.eventually
    (gt_mem_nhds (show ‖(0 : AntiWick.Fock AllMode)‖ < η by simpa using hη))]
    with h hh hh' g hg hgb _ _ he
  have hle (z : Labels) : g z ≤ f h z := by
    unfold f
    split
    · exact (he z (hV (by assumption))).le
    · exact (le_abs_self _).trans (hgb z)
  refine (operator_mono g hg hgb (hf h) (hb h) hle (ψ h).val).trans ?_
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (by rw [Submodule.norm_coe,hψ h hh,one_mul]; exact hh'.le))

theorem fixed_localized {v : ↥neutral} (hv : ‖v‖ = 1) :
    Localized 0 (fun _ => v) :=
  center_localized (fun _ _ => hv) tendsto_const_nhds

#print axioms center_localized
#print axioms fixed_localized
end ADM.Quantum.Osgood
