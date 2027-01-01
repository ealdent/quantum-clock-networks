import ModularTime.AreaVacuumScore

/-! Integration of the weighted score identity with zero prior
endpoints. Smooth clipping may be used before taking a limit. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open Real MeasureTheory Set
open scoped InnerProductSpace
set_option maxHeartbeats 1750000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E →L[ℝ] E} {q v e : ℝ → E} {r dr g dg : ℝ → ℝ} {a b w : ℝ}

theorem weighted_score (hab : a ≤ b) (hw : 0 < w)
    (hX : ∀ u y z, ⟪X u y,z⟫_ℝ=⟪y,X u z⟫_ℝ)
    (hr : ∀ u, HasDerivAt r (dr u) u) (hg : ∀ u, HasDerivAt g (dg u) u)
    (hq : ∀ u, HasDerivAt q (v u) u)
    (hx : ∀ u, HasDerivAt (fun t => X t (q t)) (X u (v u)-e u) u)
    (hr' : Continuous dr) (hg' : Continuous dg) (hv : Continuous v) (he : Continuous e)
    (h1 : ∀ u ∈ Icc a b, ‖q u‖ = 1)
    (h0 : ∀ u ∈ Icc a b, ⟪q u,v u⟫_ℝ=0)
    (ha : r a = 0) (hb : r b = 0) :
    (∫ u in a..b, 2*(g u*(r u)^2*⟪q u,e u⟫_ℝ)-scoreCost r dr g dg v u/w) ≤
      ∫ u in a..b, w*(r u)^2*‖X u (q u)‖^2 := by
  have hqr := continuous_iff_continuousAt.mpr (fun u => (hq u).continuousAt)
  have hrr := continuous_iff_continuousAt.mpr (fun u => (hr u).continuousAt)
  have hgr := continuous_iff_continuousAt.mpr (fun u => (hg u).continuousAt)
  have hxr := continuous_iff_continuousAt.mpr (fun u => (hx u).continuousAt)
  let f := fun u => ⟪score r dr g dg q v u,r u • X u (q u)⟫_ℝ - g u*(r u)^2*⟪q u,e u⟫_ℝ
  have hf : Continuous f := by
    have hsc : Continuous (score r dr g dg q v) := by unfold score; fun_prop
    exact (hsc.inner (𝕜:=ℝ) (hrr.smul hxr)).sub ((hgr.mul (hrr.pow 2)).mul
      (hqr.inner (𝕜:=ℝ) he))
  have hfi := hf.intervalIntegrable (μ:=volume) a b
  have hi : (∫ u in a..b, f u) = 0 := by
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=term r g q X)
      (fun u _ => term_deriv (hX u) (hr u) (hg u) (hq u) (hx u)) hfi
    simpa [term,ha,hb] using ht
  have hl : Continuous (fun u => 2*(g u*(r u)^2*⟪q u,e u⟫_ℝ)-scoreCost r dr g dg v u/w) := by
    have hsc : Continuous (scoreCost r dr g dg v) := by unfold scoreCost; fun_prop
    exact (continuous_const.mul ((hgr.mul (hrr.pow 2)).mul (hqr.inner (𝕜:=ℝ) he))).sub
      (hsc.div_const w)
  have hu := ((continuous_const (y:=w)).mul (hrr.pow 2)).mul (hxr.norm.pow 2)
  have ht := intervalIntegral.integral_mono_on hab
    ((hl.intervalIntegrable (μ:=volume) a b).add (hfi.const_mul 2))
    (hu.intervalIntegrable a b) (fun u h => by
      have hs := score_square hw (score r dr g dg q v u) (r u • X u (q u))
      rw [score_sq (h1 u h) (h0 u h),norm_smul,mul_pow,norm_eq_abs,sq_abs] at hs
      dsimp [f]
      linarith only [hs])
  rw [intervalIntegral.integral_add (hl.intervalIntegrable a b) (hfi.const_mul 2),
    intervalIntegral.integral_const_mul,hi,mul_zero,add_zero] at ht
  exact ht

end ModularTime.Gowdy.VacuumReadout
