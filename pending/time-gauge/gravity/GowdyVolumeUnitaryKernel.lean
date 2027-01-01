import GowdyVolumeUnitaryDetect

/-! # Pointwise restrictions on the full orthogonal complement without separability -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

open scoped InnerProductSpace ComplexConjugate
open VolumeSpan (X Z at_launch at_volume modulate_ready f_true f_false g_true g_false first_ne second_ne)
open ArealFree (W)
variable {Y : Kin (Fibre E F)} {c : ℝ}

/- Strong measurability suffices. Neither Hilbert space is assumed separable. -/
omit [CompleteSpace E] in
theorem zero_inner_ae {v : ℝ → E} (hv : AEStronglyMeasurable v volume)
    (h : ∀ e : E, ∀ᵐ b : ℝ, ⟪v b,e⟫_ℂ = 0) : ∀ᵐ b : ℝ, v b = 0 := by
  obtain ⟨t,⟨d,hd,hs⟩,hu⟩ := hv.isSeparable_ae_range
  haveI : Countable d := hd.to_subtype
  have hh : ∀ᵐ b : ℝ, ∀ e : d, ⟪v b,(e:E)⟫_ℂ = 0 := ae_all_iff.mpr fun e => h e
  filter_upwards [hu,hh] with b hb he
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact closure_minimal (t := {y | ⟪v b,y⟫_ℂ = 0}) (fun y hy => he ⟨y,hy⟩)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (hs hb)

theorem orthogonal_first (h : Y ∈ (image G c)ᗮ) : ∀ᵐ b : ℝ, (Y b).ofLp.1 = 0 := by
  have hm := ((WithLp.prod_continuous_ofLp 2 E F).fst).comp_aestronglyMeasurable
    (Lp.memLp Y).1
  refine zero_inner_ae hm fun e => ?_
  filter_upwards [orthogonal_packet G h true e] with b he
  rw [f_true,g_true,inner_smul_right,inner_zero_right,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left first_ne

theorem orthogonal_second (h : Y ∈ (image G c)ᗮ) :
    ∀ᵐ b : ℝ, ContinuousLinearMap.adjoint (G.B b) (Y b).ofLp.2 = 0 := by
  have ha : Continuous (fun p : ℝ × Fibre E F =>
      ContinuousLinearMap.adjoint (G.B p.1) p.2.ofLp.2) := by
    have hb := (ContinuousLinearMap.adjoint.continuous.comp G.cont).comp
      (continuous_fst (Y := Fibre E F))
    exact hb.clm_apply ((WithLp.prod_continuous_ofLp 2 E F).snd.comp continuous_snd)
  have hm := ha.comp_aestronglyMeasurable
    ((aestronglyMeasurable_id (μ := (volume : Measure ℝ))).prodMk (Lp.memLp Y).1)
  refine zero_inner_ae hm fun e => ?_
  filter_upwards [orthogonal_packet G h false e] with b he
  rw [f_false,g_false,inner_zero_right,zero_add,inner_smul_right] at he
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (mul_eq_zero.mp he).resolve_left second_ne

#print axioms zero_inner_ae
#print axioms orthogonal_first
#print axioms orthogonal_second

end ADM.Gowdy.VolumeUnitary
