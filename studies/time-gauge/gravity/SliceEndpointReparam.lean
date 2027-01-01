import SliceEndpointReparamBase

/-! # The ordered local law is invariant under reparametrization -/
noncomputable section
namespace ADM.Slice.Endpoint.Band
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {Ω : Type} [TopologicalSpace Ω] (p : Band Ω)

theorem shift_rows (L : ℝ) {t : ℝ} (ht : 0 < 1-L*t) {X Y Z : C(Ω,ℝ)}
    (h : p.Rows (t/(1-L*t)) X Y Z) :
    (p.shift L).Rows t ((1-L*t) • X) (((1-L*t)^3)⁻¹ • Y) (((1-L*t)^2)⁻¹ • Z) := by
  refine ⟨fun ω => ?_,fun ω => ?_,fun ω => ?_⟩
  · rw [ContinuousMap.smul_apply,smul_eq_mul,h.1 ω,p.shift_sqrt L ht]
    exact mul_left_comm _ _ _
  · rw [ContinuousMap.smul_apply,smul_eq_mul,h.2.1 ω,p.shift_sqrt L ht,p.shift_halfSq L]
    simp only [shift,mul_pow,div_eq_mul_inv,mul_inv]
    ring
  · rw [ContinuousMap.smul_apply,smul_eq_mul,h.2.2 ω,p.shift_q L ht,p.shift_halfSq L]
    simp only [shift,div_eq_mul_inv,mul_inv]
    ring

theorem reflect_rows {t : ℝ} {X Y Z : C(Ω,ℝ)} (h : p.Rows (-t) X Y Z) :
    p.reflect.Rows t X Y Z := by
  refine ⟨fun ω => ?_,fun ω => ?_,fun ω => ?_⟩
  · rw [p.reflect_q]
    exact h.1 ω
  · rw [p.reflect_q,p.reflect_halfSq]
    exact h.2.1 ω
  · rw [p.reflect_q,p.reflect_halfSq]
    exact h.2.2 ω

/-- The operator order stays unchanged. Only the structure of a real
algebra on the receiving side enters this argument. -/
theorem shift_law_map {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {D : C(Ω,ℝ) →L[ℝ] A} (hl : p.Law D) (L : ℝ) : (p.shift L).Law D := by
  filter_upwards [denom_near L,(shift_tendsto L).eventually hl] with t ht h
  obtain ⟨X,Y,Z,hr,he⟩ := h
  refine ⟨_,_,_,p.shift_rows L ht hr,?_⟩
  have hscale : (1-L*t)*((1-L*t)^3)⁻¹ = ((1-L*t)^2)⁻¹ := by
    field_simp [ht.ne']
  rw [map_smul,map_smul,map_smul,smul_mul_assoc,mul_smul_comm,he,← mul_smul,hscale]

theorem reflect_law_map {A : Type} [NormedRing A] [NormedSpace ℝ A]
    {D : C(Ω,ℝ) →L[ℝ] A} (hl : p.Law D) : p.reflect.Law D := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [hn.eventually hl] with t h
  obtain ⟨X,Y,Z,hr,he⟩ := h
  exact ⟨X,Y,Z,p.reflect_rows (t:=t) hr,he⟩

theorem shift_law_iff {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {D : C(Ω,ℝ) →L[ℝ] A} (L : ℝ) : (p.shift L).Law D ↔ p.Law D := by
  refine ⟨fun hl => ?_,fun hl => p.shift_law_map hl L⟩
  have he : (p.shift L).shift (-L) = p := by
    have hconst : ContinuousMap.const Ω (-L) = -ContinuousMap.const Ω L := rfl
    simp only [shift,hconst,add_neg_cancel_right]
  exact he ▸ (p.shift L).shift_law_map hl (-L)

theorem reflect_law_iff {A : Type} [NormedRing A] [NormedSpace ℝ A]
    {D : C(Ω,ℝ) →L[ℝ] A} : p.reflect.Law D ↔ p.Law D := by
  refine ⟨fun hl => ?_,p.reflect_law_map⟩
  have he : p.reflect.reflect = p := by simp only [reflect,neg_neg]
  exact he ▸ p.reflect.reflect_law_map hl

variable [CompactSpace Ω]

theorem shift_law (m : Mean Ω) (hl : p.Law m.avg) (L : ℝ) :
    (p.shift L).Law m.avg := p.shift_law_map hl L

theorem reflect_law (m : Mean Ω) (hl : p.Law m.avg) :
    p.reflect.Law m.avg := p.reflect_law_map hl

#print axioms shift_rows
#print axioms reflect_rows
#print axioms shift_law_map
#print axioms reflect_law_map
#print axioms shift_law_iff
#print axioms reflect_law_iff
#print axioms shift_law
#print axioms reflect_law

end ADM.Slice.Endpoint.Band
