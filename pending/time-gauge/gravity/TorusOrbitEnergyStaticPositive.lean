import TorusOrbitEnergyStaticForm

/-! # Comparing the physical perturbation and the positive form -/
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

theorem modalMass_pos (x : Coord) : 0 ≤ modalMass x := physicalMass_pos x

theorem StaticBounds.pos (h : StaticBounds u a e L) : 0 < L :=
  zero_lt_one.trans_le h.one

theorem StaticBounds.nonneg (h : StaticBounds u a e L) (hr : |r-s| ≤ a) (x p : Coord) :
    0 ≤ staticHessian u e r x p :=
  nonneg_of_mul_nonneg_right ((stiffness_pos x).trans (h.gradient r hr x p)) h.pos

theorem E_decomp (M : Margin u a e) (h : StaticBounds u a e L) (hd : d ∈ domain s a) :
    staticHessian u e d.1 (perturb e d).2.1 d.2.2 ≤ Estatic u e d ∧
      modalMass (thin (perturb e d).2.1) ≤ Estatic u e d ∧
      modalMass (thin d.2.2) ≤ Estatic u e d := by
  rw [static_formula M hd]
  have hp := h.nonneg (domain_iff.mp hd).1 (perturb e d).2.1 d.2.2
  have ha := modalMass_pos (thin (perturb e d).2.1)
  have hb := modalMass_pos (thin d.2.2)
  exact ⟨by linarith only [ha,hb],by linarith only [hp,hb],by linarith only [hp,ha]⟩

theorem E_pos (M : Margin u a e) (h : StaticBounds u a e L) (hd : d ∈ domain s a) :
    0 ≤ Estatic u e d := (modalMass_pos _).trans (E_decomp M h hd).2.2

theorem static_slope (M : Margin u a e) (h : StaticBounds u a e L) (hd : d ∈ domain s a) :
    modalSlope (perturb e d).2.1 ≤ L * Estatic u e d :=
  (h.gradient _ (domain_iff.mp hd).1 _ _).trans
    (mul_le_mul_of_nonneg_left (E_decomp M h hd).1 h.pos.le)

theorem static_symm (M : Margin u a e) (hr : |r-s| ≤ a) (x y : ChartState) :
    fderiv ℝ (fderiv ℝ u.H) (staticState r e) x y =
      fderiv ℝ (fderiv ℝ u.H) (staticState r e) y x :=
  ((u.analytic_H (M.center_inside hr)).contDiffAt (n:=2)).isSymmSndFDerivAt (by norm_num) x y

theorem quadratic_discriminant {A B D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ A + 2*t*B + t^2*D) : B^2 ≤ A*D := by
  rcases hD.eq_or_lt with h₀|h₀
  · subst D
    rw [mul_zero]
    by_contra! hb
    have hB : B ≠ 0 := by exact fun he => by simp [he] at hb
    specialize h (-(A+1)/(2*B))
    rw [show 2*(-(A+1)/(2*B))*B = -(A+1) by field_simp] at h
    linarith
  specialize h (-B / D)
  have hd : 0 < D := h₀
  field_simp at h
  linarith

#print axioms E_decomp
#print axioms E_pos
#print axioms static_slope
#print axioms static_symm
#print axioms quadratic_discriminant
end ADM.Quantum.Osgood
