import GowdyVolumeRotorDistance
import GowdyVolumeRotorTangent

/-! # Exact short-time distance to the nearest product

At a reciprocal-domain packet the initial slope of separation is
the product of the two transverse norms. The determinant estimate
supplies the lower limit. A moving product realizes the upper
limit to first order.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem initial_norm {u : ℝ → E} {a : ℝ} {v : E} (hd : HasDerivAt u v a)
    (h₀ : u a = 0) : Tendsto (fun t => ‖u t‖ / |t-a|) (𝓝[≠] a) (𝓝 ‖v‖) := by
  simpa only [slope_def_module,h₀,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs,
    inv_mul_eq_div] using (hasDerivAt_iff_tendsto_slope.mp hd).norm

theorem minorFactor_limit {X : ℝ → Kin E} {a : ℝ} {f : Weyl.H} {x : E}
    (h : Tendsto X (𝓝[≠] a) (𝓝 (tensor f x))) (g : Weyl.H) (y : E) :
    Tendsto (fun t => minorFactor f g x y (X t)) (𝓝[≠] a)
      (𝓝 ((‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) * (‖f‖ * ‖x‖))) := by
  have he := (h.sub (tendsto_const_nhds (x := tensor f x))).norm
  have hv := (tendsto_const_nhds (x := (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖))).mul
    ((tendsto_const_nhds (x := ‖tensor f x‖)).add ((tendsto_const_nhds (x := 6)).mul he))
  simpa only [minorFactor,sub_self,norm_zero,mul_zero,add_zero,tensor_norm] using hv

variable [CompleteSpace E] (B : Model E) {f g : Weyl.H} {x : E}

theorem approximation_limit (a : ℝ) (hfg : Reciprocal f g) (x : E) :
    Tendsto (fun t => ‖(dynamics B).U a t (tensor f x) - approximation B a f g x t‖ /
      |t-a|) (𝓝[≠] a) (𝓝 (‖reject f g‖ * ‖reject x (B.C a x)‖)) := by
  have he := initial_norm (approximation_rate B a hfg x)
    (by rw [(dynamics B).self,approximation,tangent_self,sub_self])
  rwa [norm_smul,norm_neg,Complex.norm_I,one_mul,tensor_norm] at he

theorem minor_limit (a : ℝ) (hfg : Reciprocal f g) (hf : f ≠ 0) (hx : x ≠ 0)
    (hC : reject x (B.C a x) ≠ 0) :
    Tendsto (fun t => ‖minor f (reject f g) x (reject x (B.C a x))
      ((dynamics B).U a t (tensor f x))‖ /
      minorFactor f (reject f g) x (reject x (B.C a x))
        ((dynamics B).U a t (tensor f x)) / |t-a|)
      (𝓝[≠] a) (𝓝 (‖reject f g‖ * ‖reject x (B.C a x)‖)) := by
  have hU := (tensor_rate B hfg x a).continuousAt.continuousWithinAt
    (s := ({a} : Set ℝ)ᶜ)
  rw [ContinuousWithinAt,(dynamics B).self] at hU
  have hM := minorFactor_limit hU (reject f g) (reject x (B.C a x))
  have hd := initial_norm (minor_derivative B a hfg hf hx) (by
    rw [(dynamics B).self]
    exact (tensor_product f x).minor_zero _ _ _ _)
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,
    transverse_norm hf,transverse_norm hx,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,norm_pow,norm_pow] at hd
  simp only [RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hd
  have hr := norm_pos_iff.mpr (reject_ne (hfg.independent hf))
  have hw := norm_pos_iff.mpr hC
  have hf' := norm_pos_iff.mpr hf
  have hx' := norm_pos_iff.mpr hx
  have ht := hd.div hM (by positivity)
  have he : ‖f‖^2 * ‖x‖^2 * (‖reject f g‖^2 * ‖reject x (B.C a x)‖^2) /
      (‖f‖ * ‖x‖ * (‖reject f g‖ * ‖reject x (B.C a x)‖) * (‖f‖ * ‖x‖)) =
      ‖reject f g‖ * ‖reject x (B.C a x)‖ := by field_simp
  rw [he] at ht
  exact ht.congr' (Eventually.of_forall fun _ => div_right_comm _ _ _)

theorem separation_rate (a : ℝ) (hfg : Reciprocal f g) (hf : f ≠ 0) (hx : x ≠ 0) :
    Tendsto (fun t => separation ((dynamics B).U a t (tensor f x)) / |t-a|)
      (𝓝[≠] a) (𝓝 (‖reject f g‖ * ‖reject x (B.C a x)‖)) := by
  have hu := approximation_limit B a hfg x
  have hle (t : ℝ) : separation ((dynamics B).U a t (tensor f x)) / |t-a| ≤
      ‖(dynamics B).U a t (tensor f x) - approximation B a f g x t‖ / |t-a| :=
    div_le_div_of_nonneg_right (separation_le _ (tangent_product _ _ _ _ _ _)) (abs_nonneg _)
  by_cases hC : reject x (B.C a x) = 0
  · rw [hC,norm_zero,mul_zero] at hu ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => div_nonneg Metric.infDist_nonneg (abs_nonneg _)) hle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (minor_limit B a hfg hf hx hC) hu
    (fun _ => div_le_div_of_nonneg_right
      (minor_separation (reject_left hf g) (reject_left hx (B.C a x)) _) (abs_nonneg _)) hle

theorem phase_rate (a : ℝ) (hfg : Reciprocal f g) (hf : f ≠ 0) (hx : x ≠ 0)
    {X : ℝ → Kin E}
    (h : ∀ t, ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ = 1 ∧
      X t k = z • ((dynamics B).U a t (tensor f x)) k) :
    Tendsto (fun t => separation (X t) / |t-a|) (𝓝[≠] a)
      (𝓝 (‖reject f g‖ * ‖reject x (B.C a x)‖)) :=
  (separation_rate B a hfg hf hx).congr' (Eventually.of_forall fun t => by
    dsimp only; rw [separation_phase (h t)])


#print axioms initial_norm
#print axioms minorFactor_limit
#print axioms approximation_limit
#print axioms minor_limit
#print axioms separation_rate
#print axioms phase_rate
end ADM.Gowdy.VolumeRotor
