import LatticeCharacteristicMoment
import LatticeChartPullback

/-! # Linearized constraints and actual velocities in the finite chart

The smeared ADM tests pulled back to the chart have common differential
kernel exactly ker Dmoment. At the homogeneous datum this is the whole
input space, whereas velocities of vacuum curves obey a quadratic test.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site}
open LatticeLift (spike)

theorem momentKernel_origin (S : Finset Site) (s : ℝ) :
    momentKernel ((s,0,0) : Input S) = ⊤ := by
  refine top_unique fun v _ => ?_
  rw [mem_momentKernel]
  funext j
  simp [moment_fderiv, translationVelocity, rotationVelocity]

theorem moment_scaling (r : ℝ) (v : Input S) : moment (r • v) = r^2 • moment v := by
  funext j
  rw [moment_coord_sum, Pi.smul_apply, smul_eq_mul, moment_coord_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  ring

/-- At zero TT data every neutral curve has a neutral velocity, and every
such velocity is realized by a straight line. Only one derivative is needed. -/
theorem neutral_velocity_origin_iff (s : ℝ) (v : Input S) :
    (∃ γ : ℝ → Input S, γ 0 = (s,0,0) ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), moment (γ t) = 0) ↔ moment v = 0 := by
  constructor
  · rintro ⟨γ,hγ,hv,hn⟩
    have ht := (moment_differentiable v).continuousAt.tendsto.comp hv.tendsto_slope_zero
    apply tendsto_nhds_unique ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t h
    simp only [Function.comp_apply, zero_add, hγ, moment_scaling]
    have he : moment (γ t - (s,0,0)) = moment (γ t) := by simp [moment]
    rw [he, h, smul_zero]
  · intro h
    refine ⟨fun t => (s,0,0) + t • v, by simp, ?_, Eventually.of_forall fun t => ?_⟩
    · simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add ((s,0,0) : Input S)
    · have he : moment ((s,0,0) + t • v) = moment (t • v) := by simp [moment]
      rw [he, moment_scaling, h, smul_zero]

/-- Only the mean of a spatial shift pairs with the residual charge. -/
def meanShiftTest (X : Vec R) : Vec ℝ →L[ℝ] ℝ :=
  ∑ j : I, avg (X j) • (ContinuousLinearMap.proj j : Vec ℝ →L[ℝ] ℝ)

theorem meanShiftTest_apply (X : Vec R) (m : Vec ℝ) :
    meanShiftTest X m = ∑ j : I, avg (X j) * m j := by
  simp [meanShiftTest, ContinuousLinearMap.sum_apply]

variable {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem Chart.normal_hasFDerivAt (hd : Inside s u.t d) (N : R) :
    HasFDerivAt (fun y => (g (u.z y)).H (u.W y) (minimal (3*c^2/16)) integral N)
      (0 : Input S →L[ℝ] ℝ) d :=
  (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) d).congr_of_eventuallyEq
    (hd.nhds.mono fun _ hy => u.normal hy N)

theorem Chart.shift_hasFDerivAt (hd : Inside s u.t d) (X : Vec R) :
    HasFDerivAt (fun y => (g (u.z y)).D (u.W y) integral X)
      ((meanShiftTest X).comp (fderiv ℝ moment d)) d := by
  refine ((meanShiftTest X).hasFDerivAt.comp d
    (moment_differentiable d).hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hd.nhds] with y hy
  exact (u.shift hy X).trans (meanShiftTest_apply X (moment y)).symm

/-- Quantify over all smearing fields, but vary only the finite input. -/
theorem Chart.smearedKernel_iff (hd : Inside s u.t d) (v : Input S) :
    v ∈ momentKernel d ↔
      (∀ N : R, fderiv ℝ (fun y =>
        (g (u.z y)).H (u.W y) (minimal (3*c^2/16)) integral N) d v = 0) ∧
      (∀ X : Vec R, fderiv ℝ (fun y => (g (u.z y)).D (u.W y) integral X) d v = 0) := by
  rw [mem_momentKernel]
  simp only [(u.normal_hasFDerivAt hd _).fderiv, (u.shift_hasFDerivAt hd _).fderiv,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply, implies_true, true_and]
  constructor
  · intro h X
    rw [h, map_zero]
  · intro h
    funext j
    simpa [meanShiftTest_apply, spike, apply_ite, ite_mul, avg_one] using h (spike j 1)

/-- This tests actual differentiable curves of reconstructed vacuum data. -/
theorem Chart.vacuum_velocity_origin_iff (v : Input S) :
    (∃ γ : ℝ → Input S, γ 0 = (s,0,0) ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t))) ↔
      moment v = 0 := by
  rw [← neutral_velocity_origin_iff s v]
  refine exists_congr fun γ => and_congr_right fun hγ => and_congr_right fun hv => ?_
  have ht := hv.continuousAt.tendsto
  rw [hγ] at ht
  exact eventually_congr ((ht.eventually u.near).mono fun _ hy => u.vacuum_iff hy)

/-- A travelling quadrature pair at any included site passes all linear
tests at the homogeneous datum but cannot be a velocity of a vacuum curve. -/
theorem Chart.nonintegrable_velocity (i : ↥S) :
    let v : Input S := (0,unitCoord i 0,unitCoord i 1)
    v ∈ momentKernel ((s,0,0) : Input S) ∧
    ¬ ∃ γ : ℝ → Input S, γ 0 = (s,0,0) ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) := by
  classical
  dsimp only
  rw [momentKernel_origin, u.vacuum_velocity_origin_iff]
  refine ⟨Submodule.mem_top, fun h => TensorForm.forward_ne i.val.1.property ?_⟩
  funext j
  simpa [moment_coord_sum, unitCoord, mul_ite, -Finset.univ_eq_attach] using congrFun h j

#print axioms momentKernel_origin
#print axioms neutral_velocity_origin_iff
#print axioms Chart.normal_hasFDerivAt
#print axioms Chart.shift_hasFDerivAt
#print axioms Chart.smearedKernel_iff
#print axioms Chart.vacuum_velocity_origin_iff
#print axioms Chart.nonintegrable_velocity
end ADM.Quantum.LatticeChart
