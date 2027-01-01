import SliceWeylModeVector

/-! # Actual infinitesimal pullback of a conformally flat metric
The conformal-time chart is local to a single event. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open scoped ContDiff
variable {z : One} {f : Function4} {X : Vector4}

def move (X : Vector4) (e : ℝ) (z : One) : One := z + e • (fun i => X i z)

def etaPair (v w : One) : ℝ := ∑ a, sign a * v a * w a

def column (X : Vector4) (z : One) (i : Axis) : One := fun a => grad i (X a) z

theorem move_jacobian (hX : ∀ i, DifferentiableAt ℝ (X i) z) (e : ℝ)
    (i : Axis) : fderiv ℝ (move X e) z (basisVector i) = basisVector i + e • column X z i := by
  have hV : HasFDerivAt (fun y k => X k y)
      (ContinuousLinearMap.pi (fun k => fderiv ℝ (X k) z)) z :=
    hasFDerivAt_pi.mpr (fun k => (hX k).hasFDerivAt)
  have he := ((hasFDerivAt_id z).add (hV.const_smul e)).fderiv
  change fderiv ℝ (id + e • fun y k => X k y) z _ = _
  rw [he]
  rfl

private theorem pair_basis_left (i : Axis) (v : One) :
    etaPair (basisVector i) v = sign i * v i := by
  simp [etaPair,basisVector,Pi.single_apply,mul_ite,ite_mul]

private theorem pair_basis_right (v : One) (i : Axis) :
    etaPair v (basisVector i) = sign i * v i := by
  simp [etaPair,basisVector,Pi.single_apply,mul_ite]

private theorem pair_columns (X : Vector4) (z : One) (i j : Axis) (e : ℝ) :
    etaPair (basisVector i + e • column X z i) (basisVector j + e • column X z j) =
      flat i j + e * (sign j * grad i (X j) z + sign i * grad j (X i) z) +
      e^2 * etaPair (column X z i) (column X z j) := by
  have hbase : etaPair (basisVector i) (basisVector j) = flat i j := by
    rw [pair_basis_left]
    simp [flat,basisVector,Pi.single_apply,mul_ite]
  rw [← hbase,show grad i (X j) z = column X z i j from rfl,
    show grad j (X i) z = column X z j i from rfl,← pair_basis_right,← pair_basis_left]
  simp only [etaPair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Pull back exp(2f)η under y ↦ y + e X(y) and divide by exp(2 f(z)). -/
def pull (f : Function4) (X : Vector4) (i j : Axis) (z : One) (e : ℝ) : ℝ :=
  Real.exp (2*(f (move X e z) - f z)) *
    etaPair (fderiv ℝ (move X e) z (basisVector i))
      (fderiv ℝ (move X e) z (basisVector j))

def advection (X : Vector4) (f : Function4) : Function4 :=
  fun z => fderiv ℝ f z (fun i => X i z)

theorem pull_derivative (hX : ∀ i, DifferentiableAt ℝ (X i) z) (hf : DifferentiableAt ℝ f z)
    (i j : Axis) : HasDerivAt (pull f X i j z) (displacement X (advection X f) i j z) 0 := by
  have hM : HasDerivAt (fun e => move X e z) (fun i => X i z) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (show One from fun i => X i z)).const_add z
  have hF : HasDerivAt (fun e => f (move X e z)) (advection X f z) 0 := by
    have h0 : move X 0 z = z := by simp [move]
    have h := (show DifferentiableAt ℝ f (move X 0 z) by rw [h0]; exact hf)
      |>.hasFDerivAt.comp_hasDerivAt 0 hM
    rw [h0] at h
    exact h
  have hG := ((hF.sub_const (f z)).const_mul 2).exp
  have hP := (((hasDerivAt_id' (0:ℝ)).mul_const
    (sign j * grad i (X j) z + sign i * grad j (X i) z)).const_add (flat i j)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (etaPair (column X z i) (column X z j)))
  unfold pull
  simp only [move_jacobian hX,pair_columns]
  convert hG.mul hP using 1
  simp [displacement,move]
  ring

private theorem hessian_germ {f g : Function4} (he : f =ᶠ[𝓝 z] g) :
    hessian f z = hessian g z := by
  funext i j
  have hh : grad j f =ᶠ[𝓝 z] grad j g := by
    filter_upwards [eventually_eventually_nhds.mpr he] with x hx
    change f =ᶠ[𝓝 x] g at hx
    rw [grad,grad,hx.fderiv_eq]
  change fderiv ℝ (grad j f) z _ = _
  rw [hh.fderiv_eq]
  rfl

/-- Arbitrary C³ coordinate perturbations of an arbitrary C³ conformal
background leave the linearized Weyl tensor unchanged at the event. -/
theorem pull_invariant (hX : ∀ i, ContDiffAt ℝ 3 (X i) z) (hf : ContDiffAt ℝ 3 f z) (D : Four) :
    linear (D + componentsDD (fun i j y => deriv (pull f X i j y) 0) z) = linear D := by
  have hV : ContDiffAt ℝ 3 (fun y i => X i y) z := contDiffAt_pi.mpr hX
  have ha : ContDiffAt ℝ 2 (advection X f) z :=
    (hf.fderiv_right (by norm_num)).clm_apply (hV.of_le (by norm_num))
  suffices he : componentsDD (fun i j y => deriv (pull f X i j y) 0) z =
      componentsDD (displacement X (advection X f)) z by rw [he,invariant hX ha]
  funext a b i j
  have he : (fun y => deriv (pull f X i j y) 0) =ᶠ[𝓝 z] displacement X (advection X f) i j := by
    filter_upwards [hV.eventually (by simp),hf.eventually (by simp)] with y hy hfy
    exact (pull_derivative (fun i => (contDiffAt_pi.mp hy i).differentiableAt (by norm_num))
      (hfy.differentiableAt (by norm_num)) i j).deriv
  exact congrFun (congrFun (hessian_germ he) a) b

#print axioms move_jacobian
#print axioms pull_derivative
#print axioms pull_invariant
end ADM.Slice.Tidal.Mode
