import TorusQuadraticSchrodingerNumber

/-! # The strong solutions are continuously differentiable -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open AntiWick.Infinite.Occupation (fock_mass)
open Essential (hamiltonian Weak stop stop_tendsto stop_cap)
namespace Schrodinger

private theorem weighted_congr (hx : regular x) (hy : regular y) (h : x = y) :
    weighted x hx = weighted y hy := by
  subst y
  rfl

theorem weighted_continuous (s c : ℝ) (A : Finset Site) (r : ℝ) (hx : regular x) :
    Continuous (fun t => weighted _ (propagate_preserves_regular s c A r t hx)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let a := |t|+1
  let b := fun q : ℝ => Real.exp (momentRate s c A a * |q-t|)
  have ht : |t| < a := lt_add_one _
  have hb : Continuous b := by unfold b; fun_prop
  have h₀ : b t = 1 := by simp [b]
  refine continuousAt_weighted _ (propagate_derivative s c A r t hx).continuousAt
    hb.continuousAt h₀ ?_
  filter_upwards [(continuous_abs.continuousAt (x:=t)).eventually (gt_mem_nhds ht)] with q hq
  have hv := growth s c A ht.le hq.le (propagate_preserves_regular s c A r t hx)
  exact (congrArg norm (weighted_congr _ _ (propagate_comp s c A r t q x).symm)).le.trans hv

theorem H_relative (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ t : ℝ, |t| ≤ a → ∀ (x y : Space) (hx : regular x) (hy : regular y),
      dist (H s c A x hx t) (H s c A y hy t) ≤ C * dist (weighted x hx) (weighted y hy) := by
  obtain ⟨C,hC,h⟩ := core_W s c A a
  refine ⟨C,hC,fun t ht x y hx hy => ?_⟩
  refine le_of_tendsto' ((core_tendsto s c A hx t).dist (core_tendsto s c A hy t)) fun N => ?_
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (h N t ht _).trans (mul_le_mul_of_nonneg_left (W_dist hx hy N) hC.le)

theorem graph_continuous (s c : ℝ) (A : Finset Site) (r : ℝ) (hx : regular x) :
    Continuous (fun t => (hamiltonian s c A t).H
      ⟨propagate s c A r t x,propagate_mem s c A r t hx⟩) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨C,_,h⟩ := H_relative s c A (|t|+1)
  let Z := fun q => weighted _ (propagate_preserves_regular s c A r q hx)
  have hz : Tendsto (fun q => C * dist (Z t) (Z q)) (𝓝 t) (𝓝 0) := by
    have hl : Tendsto Z (𝓝 t) (𝓝 (Z t)) := (weighted_continuous s c A r hx).tendsto t
    simpa only [dist_self,mul_zero] using ((tendsto_const_nhds (x:=Z t)).dist hl).const_mul C
  refine ((H_continuous s c A (propagate_preserves_regular s c A r t hx)).tendsto t).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [(continuous_abs.continuousAt (x:=t)).eventually
    (gt_mem_nhds (lt_add_one |t|))] with q hq
  exact h q hq.le _ _ (propagate_preserves_regular s c A r t hx)
    (propagate_preserves_regular s c A r q hx)

end Schrodinger

theorem propagate_C1 (s c : ℝ) (A : Finset Site) (r : ℝ) (hx : regular x) :
    ContDiff ℝ 1 (fun t => propagate s c A r t x) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (propagate_derivative s c A r t hx).differentiableAt,?_⟩
  have h : deriv (fun t => propagate s c A r t x) =
      fun t => (-Complex.I) • (hamiltonian s c A t).H
        ⟨propagate s c A r t x,propagate_mem s c A r t hx⟩ :=
    funext fun t => (propagate_derivative s c A r t hx).deriv
  rw [h]
  exact (Schrodinger.graph_continuous s c A r hx).const_smul _

#print axioms Schrodinger.weighted_continuous
#print axioms Schrodinger.graph_continuous
#print axioms propagate_C1

end ADM.Quantum.Osgood.Quadratic
