import GowdyOperatorRadial

/-!
# Uniformly bounded physical inputs with linearly growing output
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Product Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos freq_tendsto)

theorem source_test_bound (i : ℕ) : ‖(packet (source i)).val‖ ≤ Back.period := by
  let w := source i
  have h : ‖gen w‖ = 1 := by
    have e := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gen w)
    rw [gen_inner,RCLike.one_re] at e
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using e)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := Back.period) (f := fun θ => shift θ (gen w)) (C := 1)
    (fun θ _ => ((shift θ).norm_map _).trans h |>.le)
  rw [sub_zero,one_mul,abs_of_pos (by unfold Back.period; positivity)] at he
  exact he

theorem excitation_even (i j : ℕ) (h : j ≠ i) :
    reflectAt j (excitation i) = excitation i := by
  rw [excitation,burst,map_smul,reflect_other _ _ _ rfl h]

theorem source_inner (A : Prescription) (i : ℕ) (m : ℝ)
    (hm : HasSum (fun j => (A.F j).mean - A.c j) m) :
    ⟪excitation i,A.act (source i)⟫_ℂ = gauss * ((m:ℂ)/2 + offset (A.F i)) := by
  have hh := (A.term_sum (source i)).hasSum.mapL (innerSL ℂ (excitation i))
  have hg := ((hm.mapL Complex.ofRealCLM).mul_left 2).mul_right (gauss/4)
  have e := hh.sub hg
  change HasSum (fun j => ⟪excitation i,A.term (source i) j⟫_ℂ -
      tracePart (A.F j) (A.c j) * (gauss/4))
      (⟪excitation i,A.act (source i)⟫_ℂ - 2 * (m:ℂ) * (gauss/4)) at e
  have h := e.tsum_eq
  rw [tsum_eq_single i,Prescription.term,source_local] at h
  · linear_combination -h
  · intro j hj
    have hz : ⟪excitation i,burst (source i) j⟫_ℂ = 0 := by
      rw [←inner_conj_symm,odd_even (reflect_burst _ _) (excitation_even i j hj),map_zero]
    rw [Prescription.term,vacant_action _ _ _ _ (source_away i j hj),inner_add_right,
      inner_smul_right,inner_smul_right,hz,mul_zero,add_zero,excitation_source,tracePart,sub_self]

variable {s a t : ℝ}

theorem mean_sublead (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun i => (integrated (freq i) s a t).mean - (t-a)*freq i/2) atTop (𝓝 0) := by
  have e := (integrated_mean_summable hs ha ht).of_abs.tendsto_atTop_zero
  have h : Tendsto (fun i => (1/a-1/t)/16/freq i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop freq_tendsto
  have h' := e.add h
  rw [add_zero] at h'
  refine h'.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [integratedCounter_eq (freq_pos i) ha ht]
  ring

theorem pair_small (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun i => (integrated (freq i) s a t).pair) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (integrated_pair_summable hs ha ht).tendsto_atTop_zero.sqrt
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using h

def sample (s a t : ℝ) (i : ℕ) :=
  ⟪physicalPair i,gammaChange s a t (packet (source i))⟫_ℂ

theorem sample_eq (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) :
    sample s a t i =
      gauss * ((meanChange s a t:ℂ)/2 + offset (integrated (freq i) s a t)) := by
  rw [sample,gammaChange,LinearMap.smul_apply,motion_eq hs ha ht,Prescription.evaluate_packet,
    inner_smul_right]
  let A := accumulated hs ha ht
  change period⁻¹ * ⟪physicalPair i,projected (A.act (source i))⟫_ℂ = _
  rw [inner_projected]
  change period⁻¹ * (period * ⟪excitation i,A.act (source i)⟫_ℂ) = _
  rw [inv_mul_cancel_left₀ period_ne]
  exact source_inner A i (meanChange s a t) (integrated_mean_summable hs ha ht).of_abs.hasSum

def leading (a t : ℝ) := gauss * ((t-a:ℝ):ℂ)/2

theorem sample_asymptotic (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun i => sample s a t i - leading a t * freq i) atTop
      (𝓝 (gauss * ((meanChange s a t:ℂ)/2))) := by
  have hm := (Complex.continuous_ofReal.tendsto _).comp (mean_sublead hs ha ht)
  have hz := pair_small hs ha ht
  have h := ((hm.add (hz.const_mul 2)).add
    (((Complex.continuous_conj.tendsto _).comp hz).div_const 8)).const_mul gauss
  simp only [Function.comp_apply,Complex.ofReal_zero,mul_zero,map_zero,zero_div,add_zero] at h
  have hh := (tendsto_const_nhds (x := gauss * ((meanChange s a t:ℂ)/2))).add h
  rw [add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [sample_eq hs ha ht,offset,leading]
  push_cast
  ring

theorem sample_diverges (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    Tendsto (fun i => ‖sample s a t i‖) atTop atTop := by
  have hp : 0 < ‖leading a t‖ := norm_pos_iff.mpr
    (div_ne_zero (mul_ne_zero gauss_ne (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)))
      (by norm_num))
  have he : Tendsto (fun i => ‖leading a t * freq i‖) atTop atTop := by
    refine (freq_tendsto.const_mul_atTop hp).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (freq_pos i)]
  have hb := (sample_asymptotic hs ha ht).norm
  obtain ⟨B,hB⟩ := hb.isBoundedUnder_le
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [he.eventually (eventually_ge_atTop (C+B)),hB] with i hi hi'
  have h := norm_sub_le (sample s a t i) (sample s a t i - leading a t * freq i)
  rw [sub_sub_cancel] at h
  exact le_of_add_le_add_right (hi.trans (h.trans (add_le_add_left hi' _)))

theorem unbounded (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    ¬∃ C : ℝ, 0 ≤ C ∧ ∀ x : test, ‖gammaChange s a t x‖ ≤ C * ‖x.val‖ := by
  rintro ⟨C,hC,h⟩
  obtain ⟨i,hi⟩ := ((sample_diverges hs ha ht hne).eventually
    (eventually_gt_atTop (C * Back.period))).exists
  have he := norm_inner_le_norm (𝕜 := ℂ) (physicalPair i)
    (gammaChange s a t (packet (source i)))
  rw [physicalPair_orthonormal.norm_eq_one,one_mul] at he
  exact hi.not_ge (he.trans ((h _).trans (mul_le_mul_of_nonneg_left (source_test_bound i) hC)))

#print axioms source_test_bound
#print axioms source_inner
#print axioms mean_sublead
#print axioms pair_small
#print axioms sample_eq
#print axioms sample_asymptotic
#print axioms sample_diverges
#print axioms unbounded
end ADM.Gowdy.Operator
