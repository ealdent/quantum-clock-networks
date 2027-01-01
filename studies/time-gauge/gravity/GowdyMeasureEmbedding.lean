import GowdyMeasureFinite

/-! # Position realization of the whole countable oscillator space -/
noncomputable section
namespace ADM.Gowdy.Position.Chart
open MeasureTheory ProbabilityTheory Set Filter Product
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 190000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (r : Chart μ)

abbrev Wave := Lp ℂ 2 r.base

def wave (f : Word r.h) : r.Wave := (r.packet_mem (Finset.range (level f)) f.val).toLp _

theorem packet_extend (f : Word r.h) {s t : Finset ℕ} (hs : s ⊆ t)
    (hf : ∀ i ∉ s, f.val i = r.h.val) : r.packet s f.val =ᵐ[r.base] r.packet t f.val := by
  filter_upwards [r.vacuum_all] with x hx
  exact Finset.prod_subset hs (fun i _ hi => by rw [hf i hi,hx])

theorem wave_ae (f : Word r.h) (s : Finset ℕ) (hf : ∀ i ∉ s, f.val i = r.h.val) :
    ⇑(r.wave f) =ᵐ[r.base] r.packet s f.val := by
  let t := Finset.range (level f)
  have ht (i : ℕ) (hi : i ∉ t) : f.val i = r.h.val :=
    after_level f i (le_of_not_gt (fun e => hi (Finset.mem_range.mpr e)))
  exact ((r.packet_mem t f.val).coeFn_toLp.trans
    (r.packet_extend f (Finset.subset_union_left (s₁ := t) (s₂ := s)) ht)).trans
    (r.packet_extend f Finset.subset_union_right hf).symm

theorem wave_inner (f g : Word r.h) : ⟪r.wave f,r.wave g⟫_ℂ = kernel f g := by
  let N := max (level f) (level g)
  have hf (i : ℕ) (hi : i ∉ Finset.range N) : f.val i = r.h.val :=
    after_level f i ((le_max_left _ _).trans (le_of_not_gt fun e => hi (Finset.mem_range.mpr e)))
  have hg (i : ℕ) (hi : i ∉ Finset.range N) : g.val i = r.h.val :=
    after_level g i ((le_max_right _ _).trans (le_of_not_gt fun e => hi (Finset.mem_range.mpr e)))
  rw [L2.inner_def]
  refine Eq.trans ?_ (r.packet_inner (Finset.range N) f.val g.val)
  apply integral_congr_ae
  filter_upwards [r.wave_ae f _ hf,r.wave_ae g _ hg] with x h₁ h₂
  simp only [h₁,h₂]

private theorem raw_inner (x y : Formal r.h) :
    ⟪Finsupp.linearCombination ℂ r.wave x,Finsupp.linearCombination ℂ r.wave y⟫_ℂ = form x y := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,form]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left,inner_smul_right,r.wave_inner,mul_assoc]

private def raw : Formal r.h →ₗᵢ[ℂ] r.Wave where
  toLinearMap := Finsupp.linearCombination ℂ r.wave
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),r.raw_inner]
    rfl

private def extend : Space r.h →L[ℂ] r.Wave :=
  r.raw.toContinuousLinearMap.extend (embed r.h).toContinuousLinearMap (embed_dense r.h)
    (embed r.h).isometry.isUniformInducing

private theorem extend_embed (x : Formal r.h) : r.extend (embed r.h x) = r.raw x := by
  exact ContinuousLinearMap.extend_eq _ (embed r.h).toContinuousLinearMap
    (embed_dense r.h) (embed r.h).isometry.isUniformInducing x

def observe : Space r.h →ₗᵢ[ℂ] r.Wave where
  toLinearMap := r.extend.toLinearMap
  norm_map' x := by
    change ‖r.extend x‖ = ‖x‖
    refine (embed_dense r.h).induction_on x
      (isClosed_eq r.extend.continuous.norm continuous_norm) fun a => ?_
    rw [r.extend_embed,r.raw.norm_map,(embed r.h).norm_map]

theorem observe_ket (f : Word r.h) : r.observe (ket f) = r.wave f := by
  change r.extend (embed r.h (Finsupp.single f 1)) = _
  rw [r.extend_embed]
  change Finsupp.linearCombination ℂ r.wave (Finsupp.single f 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem observe_ket_ae (f : Word r.h) (s : Finset ℕ) (hf : ∀ i ∉ s, f.val i = r.h.val) :
    ⇑(r.observe (ket f)) =ᵐ[r.base] fun x => ∏ i ∈ s, f.val i (x i) / r.h.val (x i) := by
  rw [r.observe_ket]
  exact r.wave_ae f s hf

theorem observe_reference :
    ⇑(r.observe (ket (reference r.h))) =ᵐ[r.base] fun _ => 1 := by
  simpa only [Finset.prod_empty] using r.observe_ket_ae (reference r.h) ∅ (fun _ _ => rfl)

#print axioms wave_inner
#print axioms observe
#print axioms observe_ket_ae
#print axioms observe_reference
end ADM.Gowdy.Position.Chart
