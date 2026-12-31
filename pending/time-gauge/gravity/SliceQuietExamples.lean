import SliceQuietSquare
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Spatial L² costs suffice on their own and pass to controlled weak limits -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
attribute [local instance] cell_finite

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ}
  {F : X → Op E} {y z : Op E} {L : ℝ}

private theorem square_mass (hi : Integrable F cell)
    (hs : Integrable (fun x => ‖F x‖ ^ 2) cell) :
    (∫ x, ‖F x‖ ∂cell)^2 ≤ cell.real univ * (∫ x, ‖F x‖^2 ∂cell) := by
  have hF : MemLp (fun x => ‖F x‖) (ENNReal.ofReal 2) cell := by
    rw [ENNReal.ofReal_ofNat]
    exact ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hs).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ:=cell) (p:=2) (q:=2) (Real.holderConjugate_iff.mpr (by norm_num))
    (f:=fun _ => (1:ℝ)) (g:=fun x => ‖F x‖)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
    (memLp_const (1:ℝ)) hF
  simp only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,integral_const,
    smul_eq_mul,mul_one] at h
  have hh := pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) h 2
  rwa [mul_pow,Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh

theorem Controlled.square_basic (h : Controlled (SquareRead G g t) y L) :
    Controlled (BasicRead G g t) y (L * cell.real univ) := by
  refine ⟨mul_nonneg h.nonneg measureReal_nonneg,fun b d hd he => ?_⟩
  rw [mul_assoc]
  refine h.estimate b _ (mul_nonneg measureReal_nonneg hd) ?_
  rintro _ _ ⟨F,hF,hi,hs,rfl,rfl⟩
  rw [← mul_assoc,mul_comm _ (cell.real univ)]
  exact (he _ _ ⟨F,hF,hi,rfl,rfl⟩).trans (mul_le_mul_of_nonneg_right (square_mass hi hs) hd)

/-- On a finite cell no extra L¹ comparison has to be provided. -/
theorem SquareFits.of_control (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (h : Controlled (SquareRead G g t) y L) : SquareFits G g t y :=
  ⟨⟨hb,hg,_,h.square_basic⟩,L,h⟩

theorem SquareFits.bounded (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (hF : LocalRead (jointReads G g) t F) (hi : Integrable F cell)
    {C : ℝ} (hC : ∀ᵐ x ∂cell, ‖F x‖ ≤ C) : SquareFits G g t (∫ x, F x ∂cell) := by
  refine SquareFits.mean hb hg hF hi ((integrable_const (C^2)).mono'
    (hi.norm.aestronglyMeasurable.pow 2) ?_)
  filter_upwards [hC] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem SquareFits.add (hy : SquareFits G g t y) (hz : SquareFits G g t z) :
    SquareFits G g t (y+z) := by
  obtain ⟨_,h⟩ := hy.square
  obtain ⟨_,k⟩ := hz.square
  exact of_control hy.box hy.graphs (h.add k)

theorem SquareFits.mul (hy : SquareFits G g t y) (hz : SquareFits G g t z) :
    SquareFits G g t (y*z) := by
  obtain ⟨_,h⟩ := hy.square
  obtain ⟨_,k⟩ := hz.square
  exact of_control hy.box hy.graphs (h.mul k)
end Normed

section Hilbert
/-- Every spatially constant locally generated observable is itself
a square-integrable normalized mean. -/
theorem SquareFits.constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ} {y : Op E}
    (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (h : LocalRead (jointReads G g) t (fun _ => y)) : SquareFits G g t y := by
  have hv : cell.real univ = (2 * Real.pi)^3 := by
    rw [measureReal_def,cell,Measure.restrict_apply_univ,slopeBox,Real.volume_Icc_pi_toReal]
    · simp [Finset.prod_const]
    · intro i
      change 0 ≤ 2 * Real.pi
      positivity
  have hmass : 0 < cell.real univ := by rw [hv]; positivity
  have he := SquareFits.mean hb hg (h.smul (fun _ => (cell.real univ)⁻¹))
    (integrable_const ((cell.real univ)⁻¹ • y))
    (integrable_const (‖(cell.real univ)⁻¹ • y‖^2))
  rwa [integral_const,smul_inv_smul₀ hmass.ne'] at he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ}
  {y : Op E} {L : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Op E}

/-- The bound passes to the weak operator limit, by testing a fixed
commutator against the vector which is its limiting output. -/
theorem Controlled.weak_limit {R : Op E → ℝ → Prop}
    (h : ∀ i, Controlled R (P i) L)
    (hy : ∀ u v : E, Tendsto (fun i => ⟪u,P i v⟫_ℂ) l (𝓝 ⟪u,y v⟫_ℂ)) :
    Controlled R y L := by
  obtain ⟨i,_⟩ := Filter.nonempty_of_mem (univ_mem : Set.univ ∈ l)
  have hL := (h i).nonneg
  refine ⟨hL,fun b d hd he => ?_⟩
  unfold defect
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  let v := (y * b - b * y) x
  have hl : Tendsto (fun i => ⟪v,(P i * b - b * P i) x⟫_ℂ) l (𝓝 ⟪v,v⟫_ℂ) := by
    change Tendsto _ _ (𝓝 ⟪v,(y * b - b * y) x⟫_ℂ)
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left b]
    exact (hy v (b x)).sub (hy (ContinuousLinearMap.adjoint b v) x)
  have hh : ‖⟪v,v⟫_ℂ‖ ≤ ‖v‖ * (Real.sqrt (L*d) * ‖x‖) := by
    refine le_of_tendsto hl.norm (Eventually.of_forall fun j => ?_)
    have hj := (Real.le_sqrt (norm_nonneg _) (mul_nonneg hL hd)).mpr
      ((h j).estimate b d hd he)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((P j*b-b*P j).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hj (norm_nonneg _))) (norm_nonneg _))
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    positivity
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg v),pow_two] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hv)

theorem SquareFits.weak_limit (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (h : ∀ i, Controlled (SquareRead G g t) (P i) L)
    (hy : ∀ u v : E, Tendsto (fun i => ⟪u,P i v⟫_ℂ) l (𝓝 ⟪u,y v⟫_ℂ)) :
    SquareFits G g t y :=
  of_control hb hg (Controlled.weak_limit h hy)
end Hilbert

#print axioms Controlled.square_basic
#print axioms SquareFits.of_control
#print axioms SquareFits.bounded
#print axioms SquareFits.constant
#print axioms SquareFits.add
#print axioms SquareFits.mul
#print axioms Controlled.weak_limit
#print axioms SquareFits.weak_limit
end ADM.Slice
