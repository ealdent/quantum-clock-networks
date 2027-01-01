import SliceShiftEnergyDense
import SliceShiftEnergyReading

/-! # Every real energy expectation occurs on the translation model -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem evolves (t : ℝ) : EvolvesAt unitary t where
  joint := U_joint
  inner x y := (U t).inner_map_map x y
  dense := orbit_dense unitary U_joint unitary_zero unitary_add t

/-- Every expectation occurs, because the bounded sine reading has
a commuting rate of norm one at each instant. -/
theorem attains (t e : ℝ) : Attains unitary t e := by
  have hn : cosineView t ≠ 0 := by
    intro he
    have h := cosineView_norm t
    rw [he,norm_zero] at h
    exact zero_ne_one h
  exact (evolves t).unrestricted sine_hermitian sine_intertwine (sineView_deriv t)
    (cosineView_hermitian t) (sineView_commute t t) hn e

/-- One normalized initial state, with a differentiable orbit for all
real times, realizes the prescribed expectation throughout the orbit. -/
theorem attains_all_times (e : ℝ) :
    ∃ x w : H, ‖x‖ = 1 ∧ ∀ t : ℝ,
      HasDerivAt (fun s => unitary s x) (unitary t w) t ∧
      -(⟪unitary t x,unitary t w⟫_ℂ).im = e := by
  obtain ⟨x,w,hx,hd,he⟩ := attains 0 e
  rw [unitary_zero,ContinuousLinearMap.one_apply] at he
  refine ⟨x,w,hx,fun t => ⟨?_,?_⟩⟩
  · have hr : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hd' : HasDerivAt (fun s => unitary (s-t) x) w t := by
      simpa only [Function.comp_def,one_smul] using hd.scomp_of_eq t hr (sub_self t).symm
    have hs := ((unitary t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd'
    change HasDerivAt (fun s => unitary t (unitary (s-t) x)) (unitary t w) t at hs
    simpa only [← ContinuousLinearMap.mul_apply,← unitary_add,add_sub_cancel] using hs
  · rw [(evolves t).inner]
    exact he

#print axioms evolves
#print axioms attains
#print axioms attains_all_times
end ADM.Slice.Shift
