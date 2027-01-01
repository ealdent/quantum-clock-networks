import GowdySingleFiniteRisk

/-! # Uniform indistinguishability on a tight family of physical inputs -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation
open Endpoints.Tomography (logs logs_injective)
open scoped Classical

/-- The overlap of two unit vectors is small if the same finite
instrument almost surely sends them to opposite sides of an event. -/
theorem Instrument.overlap_event {A : Type} [Fintype A] (B : Instrument A fixed)
    {x y : fixed} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (F : Finset A) :
    ‖⟪x,y⟫_ℂ‖^2 ≤ 2 * B.mass x F + 2 * B.mass y Fᶜ := by
  have h (G : Finset A) :
      ‖∑ i ∈ G, ⟪B.branch i x,B.branch i y⟫_ℂ‖^2 ≤ B.mass x G * B.mass y G := by
    have hl := (norm_sum_le G (fun i => ⟪B.branch i x,B.branch i y⟫_ℂ)).trans
      (Finset.sum_le_sum (fun i _ => norm_inner_le_norm _ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq G (fun i => ‖B.branch i x‖) (fun i => ‖B.branch i y‖))
  have he : ⟪x,y⟫_ℂ = ∑ i, ⟪B.branch i x,B.branch i y⟫_ℂ := by
    simp_rw [←B.effect_inner]
    rw [←sum_inner,←ContinuousLinearMap.sum_apply,B.effect_sum,ContinuousLinearMap.one_apply]
  have hf := (h F).trans (mul_le_of_le_one_right (B.mass_bounds hx F).1 (B.mass_bounds hy F).2)
  have hg := (h Fᶜ).trans (mul_le_of_le_one_left (B.mass_bounds hy Fᶜ).1 (B.mass_bounds hx Fᶜ).2)
  rw [he,←Finset.sum_add_sum_compl F]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [hf,hg,sq_nonneg (‖∑ i ∈ F, ⟪B.branch i x,B.branch i y⟫_ℂ‖ -
    ‖∑ i ∈ Fᶜ, ⟪B.branch i x,B.branch i y⟫_ℂ‖)]

theorem orbit_continuous (v : fixed) :
    Continuous (fun z : Point => evolve z.1 z.2 v) := by
  have hc : Continuous (fun z : Point => (z.1,z.2,v)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  simpa only [Function.comp_def] using Physical.evolve_joint.comp hc

/-- An infinite relatively compact family contains arbitrarily many
distinct endpoints with the responses of any *fixed* test vector close. -/
theorem many_close {K : Set Point} (hc : IsCompact (closure K)) (hi : K.Infinite)
    (v : fixed) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ (b : Point) (p : Fin N → Point), Function.Injective p ∧
      ∀ i, p i ∈ K ∧ ‖evolve (p i).1 (p i).2 v - evolve b.1 b.2 v‖^2 < a := by
  let e := hi.natEmbedding K
  let q : ℕ → Point := fun n => (e n).val
  obtain ⟨b,_,φ,hφ,h⟩ := hc.tendsto_subseq (x:=q) (fun n => subset_closure (e n).property)
  have he := ((orbit_continuous v).tendsto b).comp h
  have ht := ((he.sub (tendsto_const_nhds (x:=evolve b.1 b.2 v))).norm.pow 2)
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds ha))
  refine ⟨b,fun i => q (φ (n+i)),?_,fun i => ⟨(e _).property,hn (n+i) (Nat.le_add_right ..)⟩⟩
  intro i j hij
  exact Fin.ext (Nat.add_left_cancel (hφ.injective (e.injective (Subtype.ext hij))))

#print axioms Instrument.overlap_event
#print axioms many_close

end ADM.Gowdy.Single
