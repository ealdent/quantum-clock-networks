import ModularTime.GowKernel

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Gaussian
open Complex (I)

variable {f g : ℝ → E} {c : ℂ} {A B : E}

theorem diagonal (w : Linked f f c) :
    Tendsto (fun u => ‖quotient f u‖^2) (𝓝[≠] 0) (𝓝 c.re) := by
  have i := (mixed w).comp (tendsto_id.prodMk tendsto_id)
  have a := (Complex.continuous_re.tendsto _).comp i
  simpa only [Function.comp_def,id_eq,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using a

theorem strong [CompleteSpace E] (w : Linked f f c) : ∃ z, HasDerivAt f z 0 := by
  simp only [hasDerivAt_iff_tendsto_slope_zero,zero_add]
  change ∃ z, Tendsto (quotient f) (𝓝[≠] 0) (𝓝 z)
  rw [← cauchy_map_iff_exists_tendsto,cauchy_map_iff]
  refine ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have l := diagonal w
  have i := (Complex.continuous_re.tendsto _).comp (mixed w)
  have a := (((l.comp tendsto_fst).sub (i.const_mul 2)).add (l.comp tendsto_snd)).sqrt
  rw [show c.re-2*c.re+c.re=0 by ring,Real.sqrt_zero] at a
  refine a.congr (fun p => ?_)
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜:=ℂ)]
  rfl

theorem pair_derivative (w : Linked f g c) (a : HasDerivAt f A 0) (b : HasDerivAt g B 0) :
    ⟪A,B⟫_ℂ=c := by
  simp only [hasDerivAt_iff_tendsto_slope_zero,zero_add] at a b
  exact tendsto_nhds_unique (a.inner (𝕜:=ℂ) b) ((mixed w).comp (tendsto_id.prodMk tendsto_id))

theorem tangent (w : Linked f g c) (i : Linked f f (1/2))
    (j : Linked g g (2*(starRingEnd ℂ c)*c))
    (a : HasDerivAt f A 0) (b : HasDerivAt g B 0) : B=(2*c) • A := by
  have g := pair_derivative w a b
  have d := pair_derivative i a a
  have e := pair_derivative j b b
  have r : ⟪B,A⟫_ℂ=(starRingEnd ℂ) c := by rw [← g,inner_conj_symm]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_left,inner_smul_right,
    inner_smul_left,inner_smul_right,g,d,e,r,map_mul,map_ofNat]
  ring
end Gaussian
end ModularTime.Gowdy

