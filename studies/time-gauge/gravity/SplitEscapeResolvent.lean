import SplitEscape

/-! # Strong escape in moving resolvent windows -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Poly β κ → H} {x y : ℕ → H} {z : ℕ → ℂ} {a Z : ℂ}

/-- Imaginary part identity for a width-scaled resolvent vector. -/
theorem resolvent_bound {u v g : H} {ζ : ℂ}
    (h : (⟪u,v⟫_ℂ).im = 0) (hi : ζ.im ≠ 0)
    (he : v - ζ • u = (ζ.im:ℂ) • g) :
    ‖u‖^2 ≤ ‖⟪u,g⟫_ℂ‖ := by
  have e := congrArg (fun x => (⟪u,x⟫_ℂ).im) he
  have hsq : ⟪u,u⟫_ℂ = ((‖u‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow,RCLike.ofReal_eq_complex_ofReal]
  simp only [inner_sub_right,inner_smul_right,Complex.sub_im,hsq,h,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,zero_add,add_zero,zero_sub] at e
  have e1 : -‖u‖^2 = (⟪u,g⟫_ℂ).im := by
    apply mul_left_cancel₀ hi
    rw [mul_neg,e]
  exact le_trans (by rw [←e1,abs_neg,abs_of_nonneg (sq_nonneg _)]) (Complex.abs_im_le_norm _)

variable {s : ℕ → ℝ}

/-- Every width-scaled resolvent goes strongly to zero in subcritical
windows, uniformly in the sense of arbitrary moving complex centers.
Only a solution of the equation and reality on that vector are required. -/
theorem resolvent (hJ : Realizes J) (h : GaussianMoments (rescale s B) V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (hg : Graph J B x y) (g : H)
    (hy : ∀ j, (⟪x j,y j⟫_ℂ).im = 0)
    (hi : ∀ j, (z j).im ≠ 0)
    (he : ∀ j, y j - z j • x j = ((z j).im:ℂ) • g)
    (hw : Tendsto (fun j => (z j).im / s j) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hb (j : ℕ) := resolvent_bound (hy j) (hi j) (he j)
  have hx : ∀ j, ‖x j‖ ≤ ‖g‖ := by
    intro j
    have hj := (hb j).trans (norm_inner_le_norm _ _)
    nlinarith [norm_nonneg (x j),norm_nonneg g]

  have hr : Tendsto (fun j => normalize s y j - ((s j:ℂ)⁻¹ * z j) • x j) atTop (𝓝 0) := by
    have h0 := (Complex.continuous_ofReal.tendsto _).comp hw
    have h1 := h0.smul (tendsto_const_nhds (x:=g))
    simp only [Complex.ofReal_zero,zero_smul] at h1
    refine h1.congr' (Eventually.of_forall fun j => ?_)
    change (((z j).im / s j : ℝ) : ℂ) • g = (s j:ℂ)⁻¹ • y j - ((s j:ℂ)⁻¹ * z j) • x j
    rw [← smul_smul,←smul_sub,he,Complex.ofReal_div,div_eq_inv_mul,
      mul_smul]
  have hz := weak_zero hJ h (symmetric_rescale hs _) hp (hg.rescaled hJ s)
    ⟨‖g‖,Eventually.of_forall hx⟩ hr g
  have h2 := squeeze_zero (fun j => sq_nonneg ‖x j‖) hb
    (tendsto_zero_iff_norm_tendsto_zero.mp hz)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp h2

#print axioms resolvent_bound
#print axioms resolvent

end ADM.Split.Escape
