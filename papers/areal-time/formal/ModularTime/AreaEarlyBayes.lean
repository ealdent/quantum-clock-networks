import ModularTime.AreaEarlyBand

/-! Scalar quantum van Trees inequality, after purification and
dilation of the estimator. View a complex Hilbert space as real,
and absorb the square root of the prior into the state vector. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : E →L[ℝ] E} {q v : ℝ → E} {a b I : ℝ}

def errorVec (X : E →L[ℝ] E) (q : ℝ → E) (u : ℝ) := X (q u) - u • q u

theorem score_deriv (hx : ∀ y z, ⟪X y,z⟫_ℝ = ⟪y,X z⟫_ℝ)
    {u : ℝ} {w : E} (hq : HasDerivAt q w u) :
    HasDerivAt (fun t => ⟪q t,errorVec X q t⟫_ℝ)
      (2*⟪w,errorVec X q u⟫_ℝ-‖q u‖^2) u := by
  have hd : HasDerivAt (errorVec X q) (X w - (u • w+q u)) u := by
    simpa only [one_smul,id_eq] using
      (X.hasFDerivAt.comp_hasDerivAt u hq).sub ((hasDerivAt_id' u).smul hq)
  have hb : HasDerivAt (fun t => ⟪q t,errorVec X q t⟫_ℝ)
      (⟪q u,X w-(u • w+q u)⟫_ℝ + ⟪w,errorVec X q u⟫_ℝ) u :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (B:=innerSL ℝ) hq hd
  convert hb using 1
  simp only [errorVec,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,← hx,real_inner_comm (q u) w]
  rw [hx (q u),real_inner_comm (X w) (q u)]
  ring

theorem score_integral (hx : ∀ y z, ⟪X y,z⟫_ℝ = ⟪y,X z⟫_ℝ)
    (hd : ∀ u, HasDerivAt q (v u) u) (hv : Continuous v)
    (ha : q a = 0) (hb : q b = 0) (hm : (∫ u in a..b, ‖q u‖^2) = 1) :
    2*(∫ u in a..b, ⟪v u,errorVec X q u⟫_ℝ) = 1 := by
  have hc := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
  have he : Continuous (errorVec X q) := (X.continuous.comp hc).sub (continuous_id.smul hc)
  have hi := ((hv.inner (𝕜:=ℝ) he).intervalIntegrable (μ:=volume) a b).const_mul 2
  have hj := (hc.norm.pow 2).intervalIntegrable (μ:=volume) a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => score_deriv hx (hd u)) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,hm,ha,hb,
    inner_zero_left,inner_zero_left,sub_zero] at h
  exact sub_eq_zero.mp h

theorem van_trees (hx : ∀ y z, ⟪X y,z⟫_ℝ = ⟪y,X z⟫_ℝ)
    (hab : a ≤ b) (hd : ∀ u, HasDerivAt q (v u) u) (hv : Continuous v)
    (ha : q a = 0) (hb : q b = 0) (hm : (∫ u in a..b, ‖q u‖^2) = 1)
    (hp : 0 < I) (hi : 4*(∫ u in a..b, ‖v u‖^2) ≤ I) :
    1/I ≤ ∫ u in a..b, ‖errorVec X q u‖^2 := by
  have hc := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
  have he : Continuous (errorVec X q) := (X.continuous.comp hc).sub (continuous_id.smul hc)
  have h₀ := (hv.norm.pow 2).intervalIntegrable (μ:=volume) a b
  have h₁ := ((hv.inner (𝕜:=ℝ) he).intervalIntegrable (μ:=volume) a b).const_mul I
  have h₂ := ((he.norm.pow 2).intervalIntegrable (μ:=volume) a b).const_mul ((I/2)^2)
  have h : 0 ≤ ∫ u in a..b, ‖v u‖^2-I*⟪v u,errorVec X q u⟫_ℝ+(I/2)^2*‖errorVec X q u‖^2 := by
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro u
    have h := sq_nonneg ‖v u - (I/2) • errorVec X q u‖
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,norm_eq_abs,sq_abs] at h
    linarith only [h]
  rw [intervalIntegral.integral_add (h₀.sub h₁) h₂,intervalIntegral.integral_sub h₀ h₁,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hi,congrArg (fun z => I*z) (score_integral hx hd hv ha hb hm)]

end ModularTime.Gowdy.Early
