import TorusQuadraticActionBoundary

/-! # Spectator dynamics on the total-number domain -/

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
open Pair (waveDen waveNum gain)

namespace Action

private theorem spectator_estimate (s c : ℝ) (A : Finset Site) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) (t : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ N : ℕ, 8 ≤ N → ∀ x y : Space,
      ‖⟪(corePath s c A N).evolve 1 0 t x,
          annihilation j N ((corePath s c A N).evolve 1 0 t y)⟫_ℂ -
        ⟪x,annihilation j N y⟫_ℂ‖ ≤
          C*‖W N x‖*‖W N y‖ / Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := edge_weight s c A |t|
  obtain ⟨D,hD,hg⟩ := W_growth s c A |t|
  refine ⟨C*D^2*|t|,by positivity,fun N hN x y => ?_⟩
  have h0 : |(0:ℝ)| ≤ |t| := (abs_zero.le.trans (abs_nonneg _))
  have hh (r : ℝ) (hr : r ∈ Icc (-|t|) |t|) :
      ‖Complex.I * ⟪(corePath s c A N).evolve 1 0 r x,
        edge s c A j N r ((corePath s c A N).evolve 1 0 r y)⟫_ℂ‖ ≤
      C * (D * ‖W N x‖) * (D * ‖W N y‖) / Real.sqrt ((N:ℝ)+1) := by
    rw [norm_mul,Complex.norm_I,one_mul]
    have hr' := abs_le.mpr hr
    exact (h j hj N hN r hr' _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hg N 0 r h0 hr' x) hC.le)
        (hg N 0 r h0 hr' y) (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _))
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (Heisenberg.rate (corePath s c A N) (annihilation j N) x y r).hasDerivWithinAt)
    hh (convex_Icc (-|t|) |t|) (abs_le.mp h0) (abs_le.mp (le_refl |t|))
  rw [TorusUnitary.Path.evolve_self,TorusUnitary.Path.evolve_self,sub_zero,Real.norm_eq_abs] at hm
  exact hm.trans_eq (by ring)

theorem spectator_pair (s c : ℝ) (A : Finset Site) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) (t : ℝ)
    (hx : regular x) (hy : regular y) :
    ⟪propagate s c A 0 t x,fullAnnihilate j (propagate s c A 0 t y)⟫_ℂ =
      ⟪x,fullAnnihilate j y⟫_ℂ := by
  obtain ⟨C,hC,h⟩ := spectator_estimate s c A j hj t
  obtain ⟨Y,hY⟩ := hy
  have ha := annihilation_strong j (tendsto_const_nhds (x:=y)) hY
  exact from_estimate (lower_tendsto s c A j 0 t x ⟨Y,hY⟩)
    ((tendsto_const_nhds (x:=x)).inner ha) hx ⟨Y,hY⟩ hC (fun N hN => h N hN x y)

end Action

theorem propagate_annihilate_outside (s c : ℝ) (A : Finset Site) (r t : ℝ) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) (hx : regular x) :
    fullAnnihilate j (propagate s c A r t x) = propagate s c A r t (fullAnnihilate j x) := by
  have h (u : ℝ) {v : Space} (hv : regular v) :
      fullAnnihilate j (propagate s c A 0 u v) = propagate s c A 0 u (fullAnnihilate j v) :=
    Action.ext _ fun y hy => Action.spectator_pair s c A j hj u hy hv
  have h' := h r (propagate_preserves_regular s c A r 0 hx)
  rw [propagate_comp,propagate_self] at h'
  rw [← propagate_comp s c A r 0 t x,h t (propagate_preserves_regular s c A r 0 hx),
    h',propagate_comp]

theorem propagate_create_outside (s c : ℝ) (A : Finset Site) (r t : ℝ) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) (hx : regular x) :
    fullCreate j (propagate s c A r t x) = propagate s c A r t (fullCreate j x) := by
  refine Action.ext _ fun y hy => ?_
  rw [fullCreate_pair _ (propagate_preserves_regular _ _ _ _ _ hy)
    (propagate_preserves_regular _ _ _ _ _ hx),propagate_annihilate_outside s c A r t j hj hy,
    LinearIsometryEquiv.inner_map_map,fullCreate_pair _ hy hx]

#print axioms Action.spectator_pair
#print axioms propagate_annihilate_outside
#print axioms propagate_create_outside

end ADM.Quantum.Osgood.Quadratic
