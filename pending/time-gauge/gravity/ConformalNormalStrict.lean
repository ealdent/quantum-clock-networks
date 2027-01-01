import ConformalNormalTest

/-! # Scalar gradients cannot be replaced by a strictly ultralocal multiplier

A mixed scalar Hessian test detects the ordinary ADM scalar spatial
energy at every smooth metric. Thus even changing the local
representative by integration by parts cannot give a strictly
ultralocal remainder for the Einstein-scalar normal.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open HJ NormalField

open Resonance

theorem scalarTest_gradient (z : Q) : ∃ f h, scalarTest z f h (ofLabel matterGradient) ≠ 0 := by
  let u := Interaction.const 0
  obtain ⟨f,h,e⟩ := potential_hess_ne_lapse u 0 1 z one_ne_zero
  have hz (b : R) :
      pairing (region.hess z (potentialDensity u 0 1) (inc b)) (inc 1) = 0 := by
    rw [potential_hess_scalar]
    have hs : region.velocity z u.slope (inc 1) = 0 := by
      simpa only [map_zero] using region.velocity_const z (inc 1) 0
    simp only [hs,zero_mul,zero_add,dot,grad,Derivation.map_one_eq_zero,
      Finset.sum_const_zero,mul_zero,map_zero]
  have ht : scalarTest z f h (ofLabel (potentialDensity u 0 1)) ≠ 0 := by
    rw [scalarTest_label,hz,sub_zero]
    exact e
  have hp : potentialDensity u 0 1 = energyDensity u 0 := by
    rw [potentialDensity,map_one,one_mul]
    rfl
  rw [hp,energy_parts,integrated_sub,map_add,map_sub,map_add,scalarTest_curvature,
    scalarTest_ultralocal _ _ _ (localPart_ultralocal u 0),zero_add,sub_zero] at ht
  exact ⟨f,h,ht⟩

theorem scalarTest_remainder (u : Interaction) (Λ : ℝ) (z : Q) :
    ∃ f h, scalarTest z f h (ofLabel (remainder u Λ)) ≠ 0 := by
  obtain ⟨f,h,e⟩ := scalarTest_gradient z
  refine ⟨f,h,?_⟩
  rw [remainder,two_mul,map_add,map_add,map_add,map_add,
    scalarTest_ultralocal _ _ _ (withoutGradient_ultralocal u Λ),zero_add,← two_mul]
  exact mul_ne_zero (by norm_num) e

theorem no_ultralocal_remainder (u : Interaction) (Λ : ℝ) {a : L} (ha : Ultralocal a) :
    ofLabel (remainder u Λ) ≠ ofLabel a := by
  intro he
  obtain ⟨f,h,e⟩ := scalarTest_remainder u Λ (flat 0)
  rw [he,scalarTest_ultralocal _ _ _ ha] at e
  exact e rfl

theorem no_ultralocal_force (u : Interaction) (Λ : ℝ) {a : L} (ha : Ultralocal a) :
    force (H u Λ 1) ≠ mult (a - 2*curvature) := by
  intro he
  rw [force_energy,trace_energy] at he
  have eq : ofLabel (remainder u Λ - 2*curvature) = ofLabel (a - 2*curvature) := by
    apply (ofLabel_eq _ _).mpr
    intro z
    have se := LinearMap.congr_fun he seed
    rw [mult_seed,mult_seed] at se
    exact Complex.ofReal_injective (by rw [← atom_apply,se,atom_apply])
  rw [integrated_sub,integrated_sub] at eq
  exact no_ultralocal_remainder u Λ ha (sub_left_inj.mp eq)

#print axioms scalarTest_gradient
#print axioms scalarTest_remainder
#print axioms no_ultralocal_remainder
#print axioms no_ultralocal_force
end ADM.Quantum.Conformal
