import GowdyVolumePropDynamics

/-! # Passing a pointwise derivative through the direct integral -/
noncomputable section
namespace ADM.Gowdy.VolumeProp
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem slope_ae {X : ℝ → Kin E} {f : ℝ → ℝ → E}
    (hx : ∀ t, ⇑(X t) =ᵐ[volume] f t) (b t : ℝ) :
    ⇑(slope X b t) =ᵐ[volume] fun k => slope (fun r => f r k) b t := by
  simp only [slope_def_module]
  filter_upwards [Lp.coeFn_smul ((t-b)⁻¹) (X t-X b),Lp.coeFn_sub (X t) (X b),
    hx t,hx b] with k hs hd ht hb
  rw [hs,Pi.smul_apply,hd,Pi.sub_apply,ht,hb]

omit [CompleteSpace E] in
private theorem slope_estimate {g w : ℝ → E} {B t b : ℝ}
    (hg : ∀ r, HasDerivAt g (w r) r)
    (hw : ∀ r ∈ Icc (b-1) (b+1), ‖w r‖ ≤ B)
    (ht : t ∈ Icc (b-1) (b+1)) (hn : t ≠ b) :
    ‖slope g b t - w b‖^2 ≤ 4 * B^2 := by
  have hb : b ∈ Icc (b-1) (b+1) := ⟨by linarith,by linarith⟩
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hg r).hasDerivWithinAt) hw (convex_Icc (b-1) (b+1)) hb ht
  have hs : ‖slope g b t‖ ≤ B := by
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_eq_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).mpr he
  have h := (norm_sub_le (slope g b t) (w b)).trans (add_le_add hs (hw b hb))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

omit [CompleteSpace E] in
theorem derivative_of_dominated {X : ℝ → Kin E} {Y : Kin E} {f w : ℝ → ℝ → E}
    {B : ℝ → ℝ} {b : ℝ}
    (hx : ∀ t, ⇑(X t) =ᵐ[volume] f t) (hy : ⇑Y =ᵐ[volume] w b)
    (hd : ∀ᵐ k ∂(volume : Measure ℝ), ∀ t, HasDerivAt (fun r => f r k) (w t k) t)
    (hi : Integrable (fun k => B k ^ 2))
    (hb : ∀ᵐ k ∂(volume : Measure ℝ), ∀ t ∈ Icc (b-1) (b+1), ‖w t k‖ ≤ B k) :
    HasDerivAt X Y b := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine dominated (fun t => slope_ae hx b t) hy ?_ (hi.const_mul 4) ?_
  · filter_upwards [hd] with k hk
    exact hasDerivAt_iff_tendsto_slope.mp (hk b)
  · have ht : Icc (b-1) (b+1) ∈ 𝓝[≠] b :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [ht,eventually_mem_nhdsWithin] with t ht' hn
    filter_upwards [hd,hb] with k hk h
    exact slope_estimate (g := fun r => f r k) (w := fun r => w r k) hk h ht' hn

#print axioms derivative_of_dominated

end ADM.Gowdy.VolumeProp
