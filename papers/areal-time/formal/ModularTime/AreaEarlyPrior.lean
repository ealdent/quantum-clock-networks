import ModularTime.AreaEarlyBayes

/-! Separate prior cost from state speed. The estimate is represented
by a fixed symmetric operator in the realified output space. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1650000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : E →L[ℝ] E} {q v : ℝ → E} {a b I : ℝ} {g r : ℝ → ℝ}

theorem orthogonal_speed {u : ℝ} (hd : HasDerivAt q (v u) u)
    (hn : ∀ t, ‖q t‖ = 1) : ⟪q u,v u⟫_ℝ = 0 := by
  have hb : HasDerivAt (fun t => ⟪q t,q t⟫_ℝ)
      (⟪q u,v u⟫_ℝ+⟪v u,q u⟫_ℝ) u :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (B:=innerSL ℝ) hd hd
  simp only [real_inner_self_eq_norm_sq,hn,one_pow] at hb
  have h := hb.unique (hasDerivAt_const u (1:ℝ))
  rw [real_inner_comm (q u) (v u)] at h
  linarith only [h]

theorem with_prior (hx : ∀ y z, ⟪X y,z⟫_ℝ = ⟪y,X z⟫_ℝ)
    (hab : a ≤ b) (hd : ∀ u, HasDerivAt q (v u) u) (hv : Continuous v)
    (hn : ∀ u, ‖q u‖ = 1) (hg : ∀ u, HasDerivAt g (r u) u) (hr : Continuous r)
    (ha : g a = 0) (hb : g b = 0) (hm : (∫ u in a..b, g u^2) = 1)
    (hp : 0 < I) (hi : ∀ u ∈ Icc a b, 4*‖v u‖^2 ≤ I) :
    1/(I + 4*(∫ u in a..b, r u^2)) ≤ ∫ u in a..b, g u^2*‖errorVec X q u‖^2 := by
  have hc := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
  have hc' := continuous_iff_continuousAt.mpr (fun u => (hg u).continuousAt)
  let w := fun u => g u • v u + r u • q u
  have hw (u : ℝ) : HasDerivAt (g • q) (w u) u := (hg u).smul (hd u)
  have hwc : Continuous w := (hc'.smul hv).add (hr.smul hc)
  have hnn := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hab
    (fun x => sq_nonneg (r x))
  have hu (u : ℝ) : (g • q) u = g u • q u := rfl
  have hn' : (∫ u in a..b, ‖(g • q) u‖^2) = 1 := by
    simpa only [hu,norm_smul,hn,mul_one,norm_eq_abs,sq_abs] using hm
  have hs : 4*(∫ u in a..b, ‖w u‖^2) ≤ I + 4*(∫ u in a..b, r u^2) := by
    have h₀ := ((hc'.pow 2).intervalIntegrable (μ:=volume) a b).const_mul I
    have h₁ := ((hr.pow 2).intervalIntegrable (μ:=volume) a b).const_mul 4
    have h₂ := ((hwc.norm.pow 2).intervalIntegrable (μ:=volume) a b).const_mul 4
    have h := intervalIntegral.integral_mono_on hab h₂ (h₀.add h₁)
      (fun u hu => by
        have he := orthogonal_speed (hd u) hn
        dsimp only [w]
        rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
          real_inner_comm (q u),he,norm_smul,norm_smul,hn]
        simp only [norm_eq_abs,mul_pow,sq_abs,mul_one]
        linarith only [mul_le_mul_of_nonneg_left (hi u hu) (sq_nonneg (g u))])
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h₀ h₁,
      intervalIntegral.integral_const_mul,hm,mul_one,intervalIntegral.integral_const_mul] at h
    exact h
  have he (u : ℝ) : errorVec X (g • q) u = g u • errorVec X q u := by
    simp only [errorVec,hu,map_smul,smul_sub,smul_comm u (g u)]
  have h := van_trees hx hab hw hwc (by simp [ha]) (by simp [hb]) hn'
    (by positivity : 0 < I + 4*(∫ u in a..b, r u^2)) hs
  simpa only [he,norm_smul,mul_pow,norm_eq_abs,sq_abs] using h

end ModularTime.Gowdy.Early
