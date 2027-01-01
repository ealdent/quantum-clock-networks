import GowdyArealFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Strong convergence and differentiation of arbitrary Hilbert sections

The representatives for fixed parameters are needed only almost everywhere.
Pointwise convergence is imposed on the explicit representatives, so no
common exceptional set over uncountably many L² equalities is needed. -/

noncomputable section
namespace ADM.Gowdy.VolumeShift
open History ArealFree ArealFourier MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_sq (x : Kin E) :
    ‖x‖^2 = ∫ k : ℝ, ‖x k‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner x x)]
  simp only [inner_self_eq_norm_sq]

theorem strong {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → Kin E} {a : ι → ℝ → E} {x : Kin E}
    (ha : ∀ i, ⇑(A i) =ᵐ[volume] a i)
    (hb : ∀ i, ∀ᵐ k : ℝ, ‖a i k‖ ≤ ‖x k‖)
    (hc : ∀ᵐ k : ℝ, Tendsto (fun i => a i k) l (𝓝 (x k))) :
    Tendsto A l (𝓝 x) := by
  let F := fun i k => ‖a i k - x k‖^2
  have hm (i : ι) : AEStronglyMeasurable (F i) (volume : Measure ℝ) := by
    have hh := (Lp.memLp (A i)).1.congr (ha i)
    exact (((hh.sub (Lp.memLp x).1).norm.aemeasurable).pow_const 2).aestronglyMeasurable
  have hd (i : ι) : ∀ᵐ k : ℝ, ‖F i k‖ ≤ 4 * ‖x k‖^2 := by
    filter_upwards [hb i] with k hk
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have he := (norm_sub_le (a i k) (x k)).trans (add_le_add_right hk ‖x k‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have ht : Tendsto (fun i => ∫ k : ℝ, F i k) l (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => 4 * ‖x k‖^2)
      (Eventually.of_forall hm) (Eventually.of_forall hd) (hi.const_mul 4) ?_
    filter_upwards [hc] with k hk
    simpa only [F,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      using (hk.sub_const (x k)).norm.pow 2
  rw [integral_zero] at ht
  have hs : Tendsto (fun i => ‖A i - x‖^2) l (𝓝 0) := by
    refine ht.congr fun i => ?_
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A i) x,ha i] with k hk he
    rw [hk,Pi.sub_apply,he]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem slope_ae {A : ℝ → Kin E} {a : ℝ → ℝ → E}
    (ha : ∀ r, ⇑(A r) =ᵐ[volume] a r) (s t : ℝ) :
    ⇑(slope A s t) =ᵐ[volume] fun k => slope (fun r => a r k) s t := by
  simp only [slope_def_module]
  filter_upwards [Lp.coeFn_smul (t-s)⁻¹ (A t - A s),Lp.coeFn_sub (A t) (A s),ha t,ha s]
    with k h₁ h₂ h₃ h₄
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]

theorem strong_derivative {A : ℝ → Kin E} {a : ℝ → ℝ → E} {x : Kin E} {s : ℝ}
    (ha : ∀ r, ⇑(A r) =ᵐ[volume] a r)
    (hd : ∀ᵐ k : ℝ, HasDerivAt (fun r => a r k) (x k) s)
    (hb : ∀ t, ∀ᵐ k : ℝ, ‖slope (fun r => a r k) s t‖ ≤ ‖x k‖) :
    HasDerivAt A x s := by
  rw [hasDerivAt_iff_tendsto_slope]
  exact strong (slope_ae ha s) hb (hd.mono fun _ hk => hasDerivAt_iff_tendsto_slope.mp hk)

#print axioms strong
#print axioms slope_ae
#print axioms strong_derivative

end ADM.Gowdy.VolumeShift
