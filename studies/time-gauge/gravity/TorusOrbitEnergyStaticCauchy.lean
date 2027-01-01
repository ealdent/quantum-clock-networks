import TorusOrbitEnergyStaticPositive

/-! # Cauchy bounds in the anisotropic Hessian -/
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
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}

theorem static_expand (M : Margin u a e) (hr : |r-s| ≤ a) (x p y q : Coord) (t : ℝ) :
    staticHessian u e r (x + t • y) (p + t • q) =
      staticHessian u e r x p +
      2*t*fderiv ℝ (fderiv ℝ u.H) (staticState r e) (0,x,p) (0,y,q) +
      t^2*staticHessian u e r y q := by
  unfold staticHessian
  rw [show ((0,x+t • y,p+t • q) : ChartState) = (0,x,p) + t • (0,y,q) from
    Prod.ext (by simp) rfl]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [static_symm M hr (0,y,q) (0,x,p)]
  ring

theorem static_cs (M : Margin u a e) (h : StaticBounds u a e L) (hr : |r-s| ≤ a)
    (x p y q : Coord) :
    (fderiv ℝ (fderiv ℝ u.H) (staticState r e) (0,x,p) (0,y,q))^2 ≤
      staticHessian u e r x p * staticHessian u e r y q :=
  quadratic_discriminant (h.nonneg hr y q) fun t => by
    rw [← static_expand M hr x p y q t]
    exact h.nonneg hr _ _

theorem static_parallelogram (M : Margin u a e) (h : StaticBounds u a e L)
    (hr : |r-s| ≤ a) (x p : Coord) :
    staticHessian u e r 0 p ≤ 2*(staticHessian u e r x p + staticHessian u e r x 0) := by
  have h₁ := static_expand M hr x p x 0 (-1)
  have h₂ := static_expand M hr x p x 0 1
  rw [show x + (-1:ℝ) • x = 0 by
    calc
      _ = (1:ℝ) • x + (-1:ℝ) • x := by rw [one_smul]
      _ = 0 := by rw [← add_smul,add_neg_cancel,zero_smul],
    smul_zero,add_zero] at h₁
  rw [one_smul,one_smul,add_zero] at h₂
  linarith only [h₁,h₂,h.nonneg hr (x+x) p]

theorem static_cs_sqrt (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (y q : Coord) {W : ℝ} (hw : 0 ≤ W)
    (hk : staticHessian u e d.1 y q ≤ W^2) :
    |staticA u e d (0,y,q)| ≤ W * Real.sqrt (Estatic u e d) := by
  have hr := (domain_iff.mp hd).1
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hw (Real.sqrt_nonneg _))).mp ?_
  rw [sq_abs,mul_pow,Real.sq_sqrt (E_pos M h hd),mul_comm (W^2)]
  exact (static_cs M h hr (perturb e d).2.1 d.2.2 y q).trans
    (mul_le_mul (E_decomp M h hd).1 hk (h.nonneg hr y q) (E_pos M h hd))

#print axioms static_expand
#print axioms static_cs
#print axioms static_parallelogram
#print axioms static_cs_sqrt
end ADM.Quantum.Osgood
