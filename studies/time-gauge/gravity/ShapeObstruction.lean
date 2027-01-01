import ShapeFlat

/-! Germ locality and spatial covariance forbid a smooth, universal local
reference half-density or scalar time with unit response. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


private theorem density_vanishes {z : Q} (hz : HomogeneousShape z) {w : ℝ} (hw : w ≠ 0)
    (a : R) (h : ∀ (x : Point) (X : Vec R) (f : R),
      SameNear x ((tangent X).X z) (scale z f) → eval x (Half.rate w X a) = 0) :
    a = 0 := by
  apply eval_ext
  intro x
  obtain ⟨f,_,hf⟩ := scale_as_shift hz x
  have e := h x (dilation x) f hf
  rw [Half.rate,map_add,dilation_dir,zero_add,map_smul,smul_eq_mul,map_mul,dilation_div] at e
  rw [map_zero]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hw)).resolve_left (by norm_num)

/-- Applies directly to every actual local metric/scalar density, without
assuming a finite list of curvature tensors. -/
theorem local_form_zero {z : Q} (hz : HomogeneousShape z) {w : ℝ} (hw : w ≠ 0)
    (a : L) (hinv : ∀ f, region.velocity z a (scale z f) = 0)
    (hcov : ∀ X, region.velocity z a ((tangent X).X z) =
      Half.rate w X (region.read z a)) : region.read z a = 0 := by
  apply density_vanishes hz hw
  intro x X f h
  rw [← hcov X,velocity_local z a x _ _ h,hinv,map_zero]

theorem fourth_homogeneous {z : Q} (hz : HomogeneousShape z) :
    region.read z fourth = 0 := by
  apply local_form_zero hz (by norm_num : (2:ℝ) ≠ 0) fourth (scale_fourth z)
  intro X
  rw [move_fourth,Half.rate]
  apply eval_ext
  intro x
  simp only [map_add,map_smul,map_mul,map_ofNat,smul_eq_mul]
  ring

/-- A germ-local field need only have the indicated directional derivatives
along shifts and scalings. No differentiability on the full configuration
space or polynomial ansatz is required. -/
theorem local_reference_zero {U : Q → Prop} {F : Q → R} (hf : Germwise U F) {z : Q}
    (hz : HomogeneousShape z) (ho : ∀ u, ∀ᶠ t in 𝓝 (0:ℝ), U (region.move z u t))
    {w : ℝ} (hw : w ≠ 0)
    (hinv : ∀ f x, HasDerivAt (fun t => eval x (F (region.move z (scale z f) t))) 0 0)
    (hcov : ∀ X x, HasDerivAt (fun t => eval x (F (region.move z ((tangent X).X z) t)))
      (eval x (Half.rate w X (F z))) 0) : F z = 0 := by
  apply density_vanishes hz hw
  intro x X f h
  exact (hcov X x).unique ((hinv f x).congr_of_eventuallyEq (germ_moves hf ho h))

/-- A scalar clock with the required volume-phase drift cannot be extended
to these data, even if the formula for the clock is freely changed. -/
theorem no_local_clock {U : Q → Prop} {F : Q → R} (hf : Germwise U F) {z : Q}
    (hz : HomogeneousShape z) (ho : ∀ u, ∀ᶠ t in 𝓝 (0:ℝ), U (region.move z u t))
    {c : ℝ} (hc : c ≠ 0)
    (hnormal : ∀ N x, HasDerivAt (fun t => eval x (F (region.move z (drift c N z) t)))
      (eval x N) 0)
    (hcov : ∀ X x, HasDerivAt (fun t => eval x (F (region.move z ((tangent X).X z) t)))
      (eval x (chart.dir X (F z))) 0) : False := by
  obtain ⟨f,hf0,h⟩ := scale_as_shift hz 0
  let N := (-2/c) • f
  have hd : drift c N z = scale z f := by
    rw [drift_eq,show (-c/2) • N = f by
      rw [show N = (-2/c) • f from rfl,smul_smul,show -c/2 * (-2/c) = 1 by field_simp,one_smul]]
  rw [← hd] at h
  have e := (hcov (dilation 0) 0).unique
    ((hnormal N 0).congr_of_eventuallyEq (germ_moves hf ho h))
  rw [dilation_dir,show N = (-2/c) • f from rfl,map_smul,smul_eq_mul,hf0] at e
  exact (mul_ne_zero (div_ne_zero (by norm_num) hc) (by norm_num)) e.symm

#print axioms local_form_zero
#print axioms fourth_homogeneous
#print axioms local_reference_zero
#print axioms no_local_clock
end ADM.Quantum.ShapeTime
