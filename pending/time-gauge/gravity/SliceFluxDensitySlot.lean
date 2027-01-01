import SliceFluxDensityDet

/-! # A single scalar density pushed by the moving coordinate map -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

def pushSlot (V : Vec R) (f : R) (s : ℝ) : R :=
  jac (undo V s) * pushScalar V f s

theorem pushSlot_zero (V : Vec R) (f : R) : pushSlot V f 0 = f := by
  rw [pushSlot,undo_zero,jac_zero,one_mul,pushScalar_zero]

theorem pushSlot_regular (V : Vec R) (f : R) : Regular (pushSlot V f) :=
  (jac_regular (undo V) (undo_regular V)).mul (push_regular V (.fixed f))

theorem pushSlot_jet (V : Vec R) (f : R) :
    JetVariation (pushSlot V f) (-(∑ i, chart.d i (V i * f))) := by
  have h := (inverse_jac_jet V).mul (pushScalar_jet V f)
  rw [undo_zero,jac_zero,pushScalar_zero] at h
  unfold pushSlot
  convert h using 1
  simp only [adv,traceGrad,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,
    one_mul]
  rw [show (∑ i, f * chart.d i (V i)) = ∑ i, chart.d i (V i) * f from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  rw [← Finset.sum_mul]
  ring

/-- Both forward and inverse Jacobians are the actual derivatives.
The scalar at the mark is divided by the forward volume change. -/
theorem pushSlot_exact (V : Vec R) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x,
      (fderiv ℝ (mark (s • V)) x).IsInvertible ∧
      (fderiv ℝ (mark (undo V s)) x).IsInvertible ∧
      0 < LinearMap.det (fderiv ℝ (mark (s • V)) x).toLinearMap ∧
      0 < LinearMap.det (fderiv ℝ (mark (undo V s)) x).toLinearMap ∧
      ∀ f, eval (mark (s • V) x) (pushSlot V f s) *
        LinearMap.det (fderiv ℝ (mark (s • V)) x).toLinearMap = eval x f := by
  filter_upwards [jac_positive V,undo_inverse V] with s hd hi
  intro x
  obtain ⟨hp,hq,he,_⟩ := hd x
  rw [← jac_eval,← jac_eval]
  refine ⟨hi.regular x,hi.symm.regular x,hp,hq,fun f => ?_⟩
  have hu : eval (mark (s • V) x) (pushScalar V f s) = eval x f :=
    congrArg (fun y => eval y f) (congrFun hi.left x)
  rw [pushSlot,map_mul,hu,mul_right_comm,he,one_mul]

#print axioms pushSlot_jet
#print axioms pushSlot_regular
#print axioms pushSlot_exact
end ADM.Slice.GraphFlux.ProperNormal
