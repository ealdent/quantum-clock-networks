import TorusMovingIdentity

/-! # Positive second-order energy identifies the first variation -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

/-- It suffices to have nonnegativity locally on the scale slice through z.
The explicit candidate tangent is homogeneous along every straight line, so
the minimum principle avoids interchanging any second spatial derivatives. -/
theorem tangent_exact (b : Gauge u) (hz : Ball s u.t z)
    (hp : ∀ᶠ d in 𝓝 z, d.1 = z.1 → 0 ≤ corrected b d z)
    (e : Input) (he : e.1 = 0) :
    fderiv ℝ u.H z e = exp z.1 * tangent b z e := by
  let F (r : ℝ) := u.H (z+r • e) - u.H z -
    exp z.1 * (r * tangent b z e - r^2 * shearGap e 0)
  have hm : IsLocalMin F 0 := by
    have ht : Tendsto (fun r : ℝ => z + r • e) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun r : ℝ => z+r • e) by fun_prop).tendsto 0
    filter_upwards [ht.eventually hz.nhds,ht.eventually hp] with r hd hh
    have hr : (z+r • e).1 = z.1 := by rw [Prod.fst_add,Prod.smul_fst,he,smul_zero,add_zero]
    have hh' := mul_nonneg (Real.exp_pos z.1).le (hh hr)
    rw [corrected,shear_smul] at hh'
    change F 0 ≤ F r
    simp only [F,zero_smul,add_zero,sub_self,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    rw [increment b hd hz hr,add_sub_cancel_left,tangent_smul]
    linarith only [hh']
  have hh : HasDerivAt (fun r : ℝ => u.H (z+r • e)) (fderiv ℝ u.H z e) 0 :=
    (u.analytic_H hz).differentiableAt.hasFDerivAt.hasLineDerivAt e
  have h₁ := hasDerivAt_id' (0:ℝ)
  have h₂ := (hh.sub_const (u.H z)).sub (((h₁.mul_const (tangent b z e)).sub
    ((h₁.pow 2).mul_const (shearGap e 0))).const_mul (exp z.1))
  have h₃ := hm.hasDerivAt_eq_zero h₂
  exact sub_eq_zero.mp (by simpa using h₃)

theorem gap_eq (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hp : ∀ᶠ e in 𝓝 z, e.1 = z.1 → 0 ≤ corrected b e z) (hr : d.1 = z.1) :
    gap u d z = exp z.1 * remainder b d z := by
  rw [gap,increment b hd hz hr,tangent_exact b hz hp _ (by rw [Prod.fst_sub,hr,sub_self])]
  ring

#print axioms tangent_exact
#print axioms gap_eq

end ADM.Quantum.Motion.Moving
