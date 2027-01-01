import TorusUncertaintyNeutral
import GowdyAllStates

/-! # Unit neutral packets in arbitrarily small position disks -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter hiding Sector
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096

variable (e : Torus.Catalog)

def ballEvent (a w : ℝ) : Set (ℝ × ℝ) := {z | a^2 * ADM.Gowdy.Weyl.radius z ≤ w^2}

theorem ballEvent_measurable (a w : ℝ) : MeasurableSet (ballEvent a w) := by
  apply measurableSet_le _ measurable_const
  unfold ADM.Gowdy.Weyl.radius
  fun_prop

theorem ground_mass (i : ℕ) (a w : ℝ) :
    (positionSquare e i a).law (Torus.ground e) (Iic (w^2)) =
      Position.born vacuum₂ (ballEvent a w) := by
  change ((Position₂.born (observe Physical.vacuumKet)).map (squared i a)) (Iic _) = _
  rw [Physical.vacuum_base,Measure.map_apply (squared_measurable _ _) measurableSet_Iic]
  exact (Position₂.paired.coordinate i).measure_preimage (ballEvent_measurable a w).nullMeasurableSet

theorem local_mass_pos (a : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < Position.born vacuum₂ (ballEvent a w) := by
  have ha : (volume : Measure (ℝ × ℝ)) ≪ Position.born vacuum₂ := by
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact ((Lp.stronglyMeasurable vacuum₂).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
    filter_upwards [Weyl.vacuum₂_ne] with z hz
    exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hz) 2)).ne'
  have hh : ballEvent a w ∈ 𝓝 (0:ℝ × ℝ) := by
    have hc : Continuous (fun z : ℝ × ℝ => a^2 * Weyl.radius z) := by unfold Weyl.radius; fun_prop
    exact hc.continuousAt (Iic_mem_nhds (show a^2 * Weyl.radius (0:ℝ × ℝ) < w^2 by
      simp only [Weyl.radius,Prod.fst_zero,Prod.snd_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_add,mul_zero]
      positivity))
  exact pos_of_ne_zero fun h => (Measure.measure_pos_of_mem_nhds volume hh).ne' (ha h)

theorem neutral_localized (i : ℕ) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ ψ : Torus.fixed e, ‖ψ‖ = 1 ∧ (positionSquare e i a).cut (Iic (w^2)) ψ = ψ := by
  let A := positionSquare e i a
  let ξ := A.cut (Iic (w^2)) (Torus.ground e)
  have hn : 0 < A.law (Torus.ground e) (Iic (w^2)) := by
    unfold A
    rw [ground_mass]
    exact local_mass_pos a hw
  have hξ : 0 < ‖ξ‖ := by
    have h := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
    rw [← measureReal_def,A.mass _ measurableSet_Iic] at h
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun z => h.ne' (by change ‖ξ‖^2 = 0; rw [z]; norm_num)))
  refine ⟨‖ξ‖⁻¹ • ξ,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hξ),inv_mul_cancel₀ hξ.ne']
  rw [← Complex.coe_smul,map_smul]
  exact congrArg (((‖ξ‖⁻¹:ℝ):ℂ) • ·) (A.repro measurableSet_Iic _)

/-- The score ceiling is sharp even for pure, translation-neutral states. -/
theorem neutral_sharp {a b : ℕ → ℝ} {h t : ℝ} (hh : h ≠ 0) (ht : 0 < t)
    (hab : ∀ i, a i * b i = h) :
    ∃ ψ : ℕ → Torus.fixed e, ∃ hψ : ∀ i, ‖ψ i‖ = 1, Tendsto
      (fun i => neutralScore e (Expectation.vector (ψ i) (hψ i)) (a i) (b i) t i) atTop (𝓝 1) := by
  choose ψ hψ hq using fun i => neutral_localized e i (a i) (disk_pos e ht i)
  have hc := ((disk_limit e t).mul_const (Real.sqrt (2/(π*|h|)))).const_add (1:ℝ)
  rw [zero_mul,add_zero] at hc
  refine ⟨ψ,hψ,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc ?_
    (fun i => neutral_bound e _ hh ht (hab i) i)⟩
  intro i
  change 1 ≤ neutralScore e (Expectation.vector (ψ i) (hψ i)) (a i) (b i) t i
  rw [neutralScore,Expectation.vector_law _ _ _ measurableSet_Iic,
    (positionSquare e i _).mass _ measurableSet_Iic,hq,hψ,one_pow]
  exact le_add_of_nonneg_right ((Expectation.vector (ψ i) (hψ i)).probability _ measurableSet_Iic).1

#print axioms ground_mass
#print axioms local_mass_pos
#print axioms neutral_localized
#print axioms neutral_sharp
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
