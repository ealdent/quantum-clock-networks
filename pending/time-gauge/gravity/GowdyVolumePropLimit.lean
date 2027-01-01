import GowdyVolumePropJoint

/-! # A dominated convergence criterion with explicit pointwise representatives -/
noncomputable section
namespace ADM.Gowdy.VolumeProp
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Kin E} {Y : Kin E} {f : ι → ℝ → E} {g : ℝ → E} {G : ℝ → ℝ}
    (hx : ∀ i, ⇑(X i) =ᵐ[volume] f i) (hy : ⇑Y =ᵐ[volume] g)
    (ht : ∀ᵐ k ∂(volume : Measure ℝ), Tendsto (fun i => f i k) l (𝓝 (g k)))
    (hg : Integrable G)
    (hd : ∀ᶠ i in l, ∀ᵐ k ∂(volume : Measure ℝ), ‖f i k - g k‖^2 ≤ G k) :
    Tendsto X l (𝓝 Y) := by
  let F := fun i k => ‖f i k - g k‖^2
  have hs (i : ι) : ⇑(X i - Y) =ᵐ[volume] fun k => f i k - g k := by
    filter_upwards [hx i,hy,Lp.coeFn_sub (X i) Y] with k hk hq hz
    rw [hz,Pi.sub_apply,hk,hq]
  have hm (i : ι) : AEStronglyMeasurable (F i) (volume : Measure ℝ) :=
    (((Lp.memLp _).ae_eq (hs i)).1.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  have hi : Tendsto (fun i => ∫ k : ℝ, F i k) l (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall hm) ?_ hg ?_
    · filter_upwards [hd] with i h
      filter_upwards [h] with k hk
      rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    · filter_upwards [ht] with k h
      simpa only [F,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
        using ((h.sub_const (g k)).norm.pow 2)
  rw [integral_zero] at hi
  have hu : Tendsto (fun i => ‖X i - Y‖^2) l (𝓝 0) := by
    refine hi.congr fun i => ?_
    rw [ArealSum.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hs i] with k hk
    rw [hk]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hu.sqrt

#print axioms dominated

end ADM.Gowdy.VolumeProp
