import SliceSpatialActionMetric

/-! The translation representation descends to the spatial torus and is strongly continuous. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

theorem T_axis (j : I) (θ : ℝ) (v : Space) : T (θ • axis j) v = rotor j θ v := by
  apply lp.ext
  funext μ
  rw [T_entry,rotor_entry]
  simp [axis,TorusAtlas.Clip.Defect.phase,character,momentum,ite_mul]

theorem T_period (d : X) (j : I) (v : Space) :
    T (d + (2*π) • axis j) v = T d v := by
  rw [T_add,T_axis]
  apply congrArg (T d)
  apply (analyze AllMode).injective
  apply Lp.ext
  filter_upwards [rotor_ae j (2*π) v] with z hz
  have ht : turn (AntiWick.Infinite.component j) (2*π) z = z := by
    funext i
    simpa [turn,Bargmann.phase] using congrFun (AntiWick.Infinite.Packet.turn_period j z 0) i
  rw [hz,Function.comp_apply,ht]

theorem T_entry_norm (v : Space) (μ : AllOcc) (d : X) :
    ‖T d v μ‖ = ‖v μ‖ := by
  rw [T_entry,norm_mul,RCLike.norm_conj,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem T_continuous (v : Space) : Continuous (fun d : X => T d v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let f : AllOcc → X → ℝ := fun μ d => ‖T d v μ - T x v μ‖^2
  have hf (μ : AllOcc) : Continuous (f μ) := by
    unfold f
    simp only [T_entry]
    fun_prop
  have hs : Summable (fun μ => ‖v μ‖^2) := by
    simpa using (lp.memℓp v).summable (by norm_num)
  have hb (μ : AllOcc) (d : X) : ‖f μ d‖ ≤ 4 * ‖v μ‖^2 := by
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := norm_sub_le (T d v μ) (T x v μ)
    rw [T_entry_norm,T_entry_norm] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by nlinarith)
  have he : (fun d : X => ∑' μ, f μ d) = (fun d : X => ‖T d v - T x v‖^2) := by
    funext d
    change ∑' μ, ‖(T d v - T x v) μ‖^2 = ‖T d v - T x v‖^2
    simpa using (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (T d v - T x v)).symm
  have hc := continuous_tsum hf (hs.mul_left 4) hb
  rw [he] at hc
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hc.tendsto x).sqrt
  simpa only [sub_self,norm_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (le_refl 0)] using ht

#print axioms T_period
#print axioms T_continuous
#print axioms T_fixed_iff
#print axioms evolvedFull_covariant
#print axioms evolvedFull_compress

end ADM.Slice.NeutralPoint
