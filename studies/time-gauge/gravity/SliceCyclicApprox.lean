import SliceAnalyticFloor
import SliceHeat
import SliceMollifyBase

/-! # Matrix coefficients of analytic approximants to arbitrary orbit vectors -/
noncomputable section
namespace ADM.Slice.Cyclic
open Filter Set Pair GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {x y : E} {c σ τ m d r : ℝ} {z : ℂ}

/-- The mass normalization also applies when the original vector is zero. -/
def heatOrbit (U : ℝ → Op E) (x : E) (σ : ℝ) (z : ℂ) : E :=
  (Real.sqrt Real.pi : ℂ)⁻¹ • ((σ:ℂ)⁻¹ • heat U x σ z)

omit [CompleteSpace E] in
theorem heatOrbit_diff (hu : GroupLaw U) (x : E) (hσ : 0 < σ) :
    Differentiable ℂ (heatOrbit U x σ) :=
  ((hu.heat_diff x hσ).const_smul _).const_smul _

theorem heatOrbit_shift (hu : GroupLaw U) (x : E) (hσ : 0 < σ) (z : ℂ) (t : ℝ) :
    heatOrbit U x σ (z+t*Complex.I) = U t (heatOrbit U x σ z) := by
  rw [heatOrbit,heatOrbit,hu.heat_shift x hσ,map_smul,map_smul]

theorem heatOrbit_limit (hu : GroupLaw U) (x : E) :
    Tendsto (fun σ => heatOrbit U x σ 0) (𝓝[>] 0) (𝓝 x) := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ht := (hu.mollify_tendsto x).const_smul (Real.sqrt Real.pi : ℂ)⁻¹
  rw [inv_smul_smul₀ hn] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  change 0 < σ at hσ
  rw [heatOrbit,hu.heat_zero x hσ,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hσ.ne')]
  rfl

/-- The energy shift multiplies the imaginary-axis coefficient by a phase. -/
def entry (U : ℝ → Op E) (c : ℝ) (x y : E) (σ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (c*z) * ⟪y,heatOrbit U x σ z⟫_ℂ

omit [CompleteSpace E] in
theorem entry_diff (hu : GroupLaw U) (c : ℝ) (x y : E) (hσ : 0 < σ) :
    Differentiable ℂ (entry U c x y σ) := by
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp (c*z)) := by fun_prop
  exact he.mul ((innerSL ℂ y).differentiable.comp (heatOrbit_diff hu x hσ))

omit [CompleteSpace E] in
private theorem estimate (hu : GroupLaw U) (hl : Lower U c) (y : E)
    {f : ℂ → E} (hd : Differentiable ℂ f)
    (hs : ∀ z : ℂ, ∀ t : ℝ, f (z+t*Complex.I) = U t (f z)) (hz : 0 ≤ z.re) :
    ‖Complex.exp (c*z) * ⟪y,f z⟫_ℂ‖ ≤ ‖y‖ * ‖f 0‖ := by
  rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm y (f z)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu.analytic_floor_norm hl hd hs hz) (norm_nonneg y)

theorem entry_bound (hu : GroupLaw U) (hl : Lower U c) (x y : E)
    (hσ : 0 < σ) (hz : 0 ≤ z.re) :
    ‖entry U c x y σ z‖ ≤ ‖y‖ * ‖heatOrbit U x σ 0‖ :=
  estimate hu hl y (heatOrbit_diff hu x hσ) (heatOrbit_shift hu x hσ) hz

/-- Uniform on the entire closed half-plane, independently of either smoothing scale. -/
theorem entry_sub (hu : GroupLaw U) (hl : Lower U c) (x y : E)
    (hτ : 0 < τ) (hσ : 0 < σ) (hz : 0 ≤ z.re) :
    ‖entry U c x y τ z - entry U c x y σ z‖ ≤
      ‖y‖ * ‖heatOrbit U x τ 0 - heatOrbit U x σ 0‖ := by
  rw [entry,entry,← mul_sub,← inner_sub_right]
  apply estimate (f := fun z => heatOrbit U x τ z - heatOrbit U x σ z) hu hl y
    ((heatOrbit_diff hu x hτ).sub (heatOrbit_diff hu x hσ)) _ hz
  intro w t
  dsimp only
  rw [heatOrbit_shift hu x hτ,heatOrbit_shift hu x hσ,map_sub]

theorem entry_boundary (hu : GroupLaw U) (c : ℝ) {t : ℝ} (hσ : 0 < σ)
    (ht : ⟪y,U t x⟫_ℂ = 0) :
    ‖entry U c x y σ (t*Complex.I)‖ ≤ ‖y‖*‖heatOrbit U x σ 0 - x‖ := by
  rw [entry,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  have he := heatOrbit_shift hu x hσ 0 t
  rw [zero_add] at he
  rw [he,Complex.mul_I_re,Complex.ofReal_im,neg_zero,mul_zero,Real.exp_zero,one_mul]
  have hb := norm_inner_le_norm (𝕜 := ℂ) y (U t (heatOrbit U x σ 0 - x))
  rw [hu.avg_orbit_norm,map_sub,inner_sub_right,ht,sub_zero] at hb
  exact hb

theorem entry_limit (hu : GroupLaw U) (c : ℝ) (x y : E) :
    Tendsto (fun σ => entry U c x y σ 0) (𝓝[>] 0) (𝓝 ⟪y,x⟫_ℂ) := by
  simp only [entry,mul_zero,Complex.exp_zero,one_mul]
  exact (innerSL ℂ y).continuous.continuousAt.tendsto.comp (heatOrbit_limit hu x)

#print axioms heatOrbit_limit
#print axioms entry_bound
#print axioms entry_sub
#print axioms entry_boundary
#print axioms entry_limit
end ADM.Slice.Cyclic
