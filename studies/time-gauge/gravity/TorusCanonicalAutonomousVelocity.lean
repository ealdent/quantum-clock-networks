import TorusCanonicalAutonomousRank
/-! # Propagation speed through a serial register -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {L : ι → ℕ} {G : Book A →L[ℂ] Book A}

/-- The speed test is independent of the origin of energy. -/
theorem Serial.shift (hg : Serial L G) (e₀ : ℝ) :
    Serial L (G - (e₀:ℂ) • (1 : Book A →L[ℂ] Book A)) := by
  intro x i h
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,PiLp.sub_apply,PiLp.smul_apply,
    hg x i h,h i (Or.inl rfl),smul_zero,sub_zero]

theorem Serial.speed_shift (hg : Serial L G) (x : Book A) (e₀ : ℝ) :
    ‖counter A L (G x) - G (counter A L x)‖ ≤
      ‖G - (e₀:ℂ) • (1 : Book A →L[ℂ] Book A)‖ * ‖x‖ := by
  have h := (hg.shift e₀).speed x
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,map_sub,map_smul,sub_sub_sub_cancel_right] using h

theorem counter_derivative (hc : IsSelfAdjoint G) (x : Book A) (t : ℝ) :
    let u := bend G hc t x
    HasDerivAt (fun r => ⟪bend G hc r x,counter A L (bend G hc r x)⟫_ℂ)
      ((-Complex.I*(1/2:ℂ)) * ⟪u, counter A L (G u) - G (counter A L u)⟫_ℂ) t := by
  dsimp only
  have h := bend_derivative hc t x
  have h' := ((counter A L).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun r => counter A L (bend G hc r x))
    (counter A L ((-Complex.I * ((1/2:ℝ):ℂ)) • G (bend G hc t x))) t at h'
  have hd := h.inner ℂ h'
  have he (u : Book A) : ⟪G u,counter A L u⟫_ℂ = ⟪u,G (counter A L u)⟫_ℂ :=
    hc.isSymmetric _ _
  convert hd using 1
  rw [map_smul,inner_smul_left,inner_smul_right,he,inner_sub_right]
  push_cast
  simp only [map_mul,map_neg,map_div₀,map_one,Complex.conj_I,neg_neg,map_ofNat]
  ring

theorem Serial.travel (hg : Serial L G) (hc : IsSelfAdjoint G) (x : Book A)
    (hx : ‖x‖ = 1) (t e₀ : ℝ) :
    (⟪bend G hc t x,counter A L (bend G hc t x)⟫_ℂ).re -
      (⟪x,counter A L x⟫_ℂ).re ≤ ‖G - (e₀:ℂ) • 1‖ / 2 * |t| := by
  let f (s : ℝ) := ⟪bend G hc s x,counter A L (bend G hc s x)⟫_ℂ
  have hd (s : ℝ) : DifferentiableAt ℝ f s := (counter_derivative (L:=L) hc x s).differentiableAt
  have hb (s : ℝ) : ‖deriv f s‖ ≤ ‖G - (e₀:ℂ) • 1‖ / 2 := by
    rw [show deriv f s = _ from (counter_derivative (L:=L) hc x s).deriv,norm_mul,
      norm_mul,norm_neg,Complex.norm_I,norm_div,norm_one,Complex.norm_ofNat,one_mul]
    have ht := norm_inner_le_norm (𝕜:=ℂ) (bend G hc s x)
      (counter A L (G (bend G hc s x)) - G (counter A L (bend G hc s x)))
    have he := ht.trans (mul_le_mul_of_nonneg_left (hg.speed_shift _ e₀) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map,hx,one_mul,mul_one] at he
    linarith
  have hu := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hd s) (fun s _ => hb s) (mem_univ 0) (mem_univ t)
  have h := (Complex.re_le_norm _).trans hu
  simpa only [f,Complex.sub_re,bend_zero,sub_zero,Real.norm_eq_abs] using h

#print axioms Serial.shift
#print axioms Serial.speed_shift
#print axioms counter_derivative
#print axioms Serial.travel

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
