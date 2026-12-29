import ConeStrip

/-! # Joint and mixed derivatives of the signed characteristic triangle -/
noncomputable section
namespace ADM.Cone
open MeasureTheory Filter
open scoped Topology Interval ContDiff
set_option maxHeartbeats 700000

def edgeX (F : Field) (p : ℝ × ℝ) := ∫ b in p.2..p.1, F (p.1,b)
def edgeY (F : Field) (p : ℝ × ℝ) := -(∫ a in p.2..p.1, F (a,p.2))

variable {F : Field}

theorem edgeX_diag (F : Field) (x : ℝ) : edgeX F (x,x) = 0 :=
  intervalIntegral.integral_same

theorem edgeY_diag (F : Field) (x : ℝ) : edgeY F (x,x) = 0 := by
  simp only [edgeY, intervalIntegral.integral_same, neg_zero]

theorem edgeX_cont (hf : Continuous F) : Continuous (edgeX F) :=
  interval_cont (F := fun w : (ℝ × ℝ) × ℝ => F (w.1.1,w.2))
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_snd continuous_fst

theorem edgeY_cont (hf : Continuous F) : Continuous (edgeY F) := (strip_cont hf).neg

theorem edgeX_dy (hf : Continuous F) (x y : ℝ) :
    HasDerivAt (fun t => edgeX F (x,t)) (-F (x,y)) y := by
  have h : Continuous (fun b => F (x,b)) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable y x)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem edgeY_dx (hf : Continuous F) (x y : ℝ) :
    HasDerivAt (fun t => edgeY F (t,y)) (-F (x,y)) x := by
  have h : Continuous (fun a => F (a,y)) := hf.comp (continuous_id.prodMk continuous_const)
  exact (h.integral_hasStrictDerivAt y x).hasDerivAt.neg

theorem triangle_hasFDerivAt (hf : Continuous F) (p : ℝ × ℝ) :
    HasFDerivAt (triangle F) (linearPair (edgeX F p) (edgeY F p)) p := by
  have h := strip_hasFDerivAt (edgeX_cont hf) (G := fun q => -F q) hf.neg (edgeX_dy hf) p
  have e : strip (fun q => -F q) p = edgeY F p := intervalIntegral.integral_neg
  rw [show edgeX F (p.2,p.2) = 0 from intervalIntegral.integral_same, sub_zero, e] at h
  exact h

theorem triangle_fderiv (hf : Continuous F) (p v : ℝ × ℝ) :
    fderiv ℝ (triangle F) p v = v.1 • edgeX F p + v.2 • edgeY F p := by
  rw [(triangle_hasFDerivAt hf p).fderiv, linearPair_apply]

/-- The integral source changes neither the value nor the gradient of initial data. -/
theorem triangle_hasFDerivAt_diag (hf : Continuous F) (x : ℝ) :
    HasFDerivAt (triangle F) (0 : (ℝ × ℝ) →L[ℝ] ℂ) (x,x) := by
  have h := triangle_hasFDerivAt hf (x,x)
  have hz : linearPair 0 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [linearPair_apply, smul_zero, zero_add, ContinuousLinearMap.zero_apply]
  rw [edgeX_diag, edgeY_diag, hz] at h
  exact h

theorem triangle_dx (hf : Continuous F) (x y : ℝ) :
    HasDerivAt (fun t => triangle F (t,y)) (edgeX F (x,y)) x :=
  ((inner_cont hf y).integral_hasStrictDerivAt y x).hasDerivAt

theorem triangle_dy (hf : Continuous F) (x y : ℝ) :
    HasDerivAt (fun t => triangle F (x,t)) (edgeY F (x,y)) y := by
  have h := (triangle_hasFDerivAt hf (x,y)).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  simpa only [Function.comp_def, linearPair_apply, zero_smul, one_smul, zero_add] using h

theorem triangle_dxy (hf : Continuous F) (x y : ℝ) :
    HasDerivAt (fun t => deriv (fun b => triangle F (t,b)) y) (-F (x,y)) x := by
  simp_rw [(triangle_dy hf _ y).deriv]
  exact edgeY_dx hf x y

theorem triangle_dyx (hf : Continuous F) (x y : ℝ) :
    HasDerivAt (fun t => deriv (fun a => triangle F (a,t)) x) (-F (x,y)) y := by
  simp_rw [(triangle_dx hf x _).deriv]
  exact edgeX_dy hf x y

private theorem of_pair {n : ℕ} {X Y : Field}
    (hd : ∀ p, HasFDerivAt F (linearPair (X p) (Y p)) p)
    (hx : ContDiff ℝ n X) (hy : ContDiff ℝ n Y) : ContDiff ℝ (n+1 : ℕ) F := by
  rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
  refine ⟨fun p => (hd p).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ F = fun p => linearPair (X p) (Y p) from funext fun p => (hd p).fderiv]
  exact ((contDiff_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight hx).add
    ((contDiff_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight hy)

theorem strip_contDiff {n : ℕ} (hf : ContDiff ℝ n F) : ContDiff ℝ n (strip F) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact strip_cont hf.continuous
  | succ n ih =>
    have h := hf
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at h
    let G : Field := fun p => fderiv ℝ F p (0,1)
    have hg : ContDiff ℝ n G := h.2.2.clm_apply contDiff_const
    have hd (a y : ℝ) : HasDerivAt (fun t => F (a,t)) (G (a,y)) y :=
      ((h.1 (a,y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y a).prodMk (hasDerivAt_id' y))
    have h0 : ContDiff ℝ n F := hf.of_le (by exact_mod_cast Nat.le_succ n)
    exact of_pair (X := F) (Y := fun p => strip G p - F (p.2,p.2))
      (strip_hasFDerivAt hf.continuous hg.continuous hd) h0
      ((ih hg).sub (h0.comp (contDiff_snd.prodMk contDiff_snd)))

theorem edgeX_contDiff {n : ℕ} (hf : ContDiff ℝ n F) : ContDiff ℝ n (edgeX F) := by
  have sw : ContDiff ℝ n (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have e : edgeX F = fun p => -strip (F ∘ Prod.swap) p.swap := by
    funext p
    exact intervalIntegral.integral_symm p.1 p.2 (f := fun t => F (p.1,t))
  rw [e]
  exact ((strip_contDiff (hf.comp sw)).comp sw).neg

theorem edgeY_contDiff {n : ℕ} (hf : ContDiff ℝ n F) : ContDiff ℝ n (edgeY F) :=
  (strip_contDiff hf).neg

/-- The triangle gains one full derivative at every finite order. -/
theorem triangle_contDiff {n : ℕ} (hf : ContDiff ℝ n F) :
    ContDiff ℝ (n+1 : ℕ) (triangle F) :=
  of_pair (X := edgeX F) (Y := edgeY F) (triangle_hasFDerivAt hf.continuous)
    (edgeX_contDiff hf) (edgeY_contDiff hf)

theorem triangle_c1 (hf : Continuous F) : ContDiff ℝ 1 (triangle F) := by
  simpa using triangle_contDiff (n := 0) (F := F) (by simpa using hf)

theorem triangle_c2 (hf : ContDiff ℝ 1 F) : ContDiff ℝ 2 (triangle F) := by
  simpa using triangle_contDiff (n := 1) (F := F) (by simpa using hf)

theorem triangle_smooth (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (triangle F) := by
  rw [contDiff_infty] at hf ⊢
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact triangle_cont (hf 0).continuous
  | succ n => exact triangle_contDiff (hf n)

#print axioms strip_contDiff
#print axioms edgeX_contDiff
#print axioms edgeY_contDiff
#print axioms triangle_contDiff
#print axioms triangle_c2
#print axioms triangle_smooth
#print axioms edgeX_cont
#print axioms edgeY_cont
#print axioms edgeX_dy
#print axioms edgeY_dx
#print axioms triangle_hasFDerivAt
#print axioms triangle_hasFDerivAt_diag
#print axioms triangle_fderiv
#print axioms triangle_dx
#print axioms triangle_dy
#print axioms triangle_dxy
#print axioms triangle_dyx
#print axioms triangle_c1
end ADM.Cone
