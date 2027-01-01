import TorusStaticRicJet

/-! # Real linearity of the local curvature variation -/
noncomputable section
namespace ADM.Quantum.TorusStaticRic
open TorusSpace
open EinsteinVertex (raised first gradient)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1000000

theorem ricciChange_zero_apply (Y : Connection R) (i j : I) :
    ricciChange chart 0 Y i j =
      (∑ k, chart.d k (Y k i j)) - ∑ k, chart.d i (Y k j k) := by
  have hs : ∀ k, slice (0 : Connection R) k = 0 := fun _ => rfl
  have ht : transpose (0 : Tensor R) = 0 := rfl
  have hz : trace (0 : Connection R) = 0 := by funext k; simp [trace,diag,slice]
  simp only [ricciChange,component,hs,ht,hz,Pi.zero_apply,zero_smul,smul_zero,
    act_zero,zero_act,add_zero,sub_zero,Pi.sub_apply,jac,Finset.sum_apply,dT]
  simp only [trace,diag,slice,map_sum]

private theorem levi_add (X Y b : Tensor R) :
    levi chart (X + Y) b = levi chart X b + levi chart Y b := by
  change raised b (first (half R) (gradient (X + Y))) = _
  rw [EinsteinVertex.gradient_add,EinsteinVertex.first_add,EinsteinVertex.raised_add₂]
  rfl

private theorem levi_smul (c : ℝ) (X b : Tensor R) :
    levi chart (c • X) b = c • levi chart X b := by
  change raised b (first (half R) (gradient (c • X))) = _
  rw [EinsteinVertex.gradient_smul,EinsteinVertex.first_mul,EinsteinVertex.raised_mul₂]
  funext i j k
  simp only [Pi.smul_apply,smul_eq_mul,← Algebra.smul_def]
  rfl

theorem variation_add (w : Q) (X Y : Tensor R) :
    variation w (X + Y) = variation w X + variation w Y := by
  have h (b : Tensor R) : ricciChange chart 0 (levi chart (X + Y) b) =
      ricciChange chart 0 (levi chart X b) + ricciChange chart 0 (levi chart Y b) := by
    funext i j
    simp only [ricciChange_zero_apply,levi_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
    abel
  rw [variation,h,pair_add]
  rfl

theorem variation_smul (w : Q) (c : ℝ) (X : Tensor R) :
    variation w (c • X) = c • variation w X := by
  simp only [variation,pair,ricciChange_zero_apply,levi_smul,Pi.smul_apply,
    Derivation.map_smul,← Finset.smul_sum,← smul_sub,mul_smul_comm]

/-- A real linear map on all periodic tensors. The derivative statement
uses the symmetric directions of the configuration space. -/
def variationLinear (w : Q) : Tensor R →ₗ[ℝ] R where
  toFun := variation w
  map_add' := variation_add w
  map_smul' := variation_smul w

theorem variation_zero (w : Q) : variation w 0 = 0 := by
  simpa only [zero_smul] using variation_smul w 0 0

#print axioms ricciChange_zero_apply
#print axioms variation_add
#print axioms variation_smul
#print axioms variationLinear
#print axioms variation_zero
end ADM.Quantum.TorusStaticRic
