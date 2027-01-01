import KernelNormSample

/-! # The ordinary L² outputs of algebraic test waves -/
noncomputable section
namespace ADM.Quantum.KernelNorm
open TorusSpace Wheeler MeasureTheory Filter HJ.Oscillation KernelTrace
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)
  (u : Interaction) (Λ : ℝ) (N : R) (d : Point)

private def test (p : Wave) : Lp ℂ 2 μ := (split_mem s u Λ N d p).toLp _

private theorem test_ae (p : Wave) :
    ⇑(test s u Λ N d p) =ᵐ[μ] fun w => splitNormal N (s.q w) u Λ d p :=
  (split_mem s u Λ N d p).coeFn_toLp

def output : Wave →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := test s u Λ N d
  map_add' p q := by
    apply Lp.ext
    filter_upwards [test_ae s u Λ N d (p+q), test_ae s u Λ N d p, test_ae s u Λ N d q,
      Lp.coeFn_add (test s u Λ N d p) (test s u Λ N d q)] with w h hp hq he
    rw [h,he,Pi.add_apply,hp,hq,map_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [test_ae s u Λ N d (c • p), test_ae s u Λ N d p,
      Lp.coeFn_smul c (test s u Λ N d p)] with w h hp he
    rw [h,RingHom.id_apply,he,Pi.smul_apply,hp,map_smul]

theorem output_ae (p : Wave) :
    ⇑(output s u Λ N d p) =ᵐ[μ] fun w => splitNormal N (s.q w) u Λ d p :=
  test_ae s u Λ N d p

theorem output_zero (p : Wave) : output s u Λ N 0 p = s.embed (H u Λ N p) := by
  apply Lp.ext
  filter_upwards [output_ae s u Λ N 0 p,s.embed_ae (H u Λ N p)] with w h k
  rw [h,k,KernelControl.split_zero]

theorem norm_identity (p : Lp ℂ 2 μ) (f : Ω → ℂ) (h : ⇑p =ᵐ[μ] f) :
    ‖p‖^2 = ∫ w, ‖f w‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p).symm.trans ?_
  rw [L2.inner_def]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun w => ‖f w‖^2))
  apply integral_congr_ae
  filter_upwards [h] with w hw
  rw [hw]
  change ⟪f w, f w⟫_ℂ = ((‖f w‖^2 : ℝ):ℂ)
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

theorem embed_bound (p : Wave) : ‖s.embed p‖^2 ≤ cost s p := by
  rw [s.embed_norm_sq]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm (s.mem p).1).mp (s.mem p))
    (integrable_energy s p) (fun _ => value_le _ _)

theorem output_graph (p : Wave) :
    ‖s.embed p‖^2 + ‖output s u Λ N d p‖^2 ≤ factor s u Λ N * cost s p := by
  rw [s.embed_norm_sq,norm_identity _ _ (output_ae s u Λ N d p),cost,← integral_const_mul]
  have hp := (memLp_two_iff_integrable_sq_norm (s.mem p).1).mp (s.mem p)
  have he := (memLp_two_iff_integrable_sq_norm (split_mem s u Λ N d p).1).mp
    (split_mem s u Λ N d p)
  rw [← integral_add hp he]
  exact integral_mono_ae (hp.add he) ((integrable_energy s p).const_mul _)
    ((bound_ae s u Λ N).mono fun _ h => h d p)

theorem output_bound (p : Wave) :
    ‖output s u Λ N d p‖^2 ≤ factor s u Λ N * cost s p :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (output_graph s u Λ N d p)

private theorem diff_sq (a b : ℂ) (r : ℝ) (ha : ‖a‖^2 ≤ r) (hb : ‖b‖^2 ≤ r) :
    ‖a-b‖^2 ≤ 4*r := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans ?_
  nlinarith only [ha,hb,sq_nonneg (‖a‖-‖b‖)]

theorem continuous_output (p : Wave) :
    Continuous (fun a : Point => output s u Λ N a p) := by
  have hc (z : Q) : Continuous (fun a => splitNormal N z u Λ a p) := by
    obtain ⟨a,b,rfl⟩ := Domain.cases _ p
    simp only [splitNormal,Region.splitOperator_wave]
    exact (Complex.continuous_ofReal.comp (region.continuous_splitH z _ _ a)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (region.continuous_splitH z _ _ b)))
  refine continuous_iff_continuousAt.mpr fun a => ?_
  let g := fun (d : Point) w => splitNormal N (s.q w) u Λ d p - splitNormal N (s.q w) u Λ a p
  have he (d : Point) : ‖output s u Λ N d p - output s u Λ N a p‖^2 =
      ∫ w, ‖g d w‖^2 ∂μ := by
    refine norm_identity _ _ ?_
    filter_upwards [Lp.coeFn_sub (output s u Λ N d p) (output s u Λ N a p),
      output_ae s u Λ N d p, output_ae s u Λ N a p] with w h hd ha
    rw [h,Pi.sub_apply,hd,ha]
  have h : Tendsto (fun d => ∫ w, ‖g d w‖^2 ∂μ) (𝓝 a) (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => 4 * (factor s u Λ N * energy (s.q w) p))
      (Eventually.of_forall fun d =>
        ((split_mem s u Λ N d p).1.sub (split_mem s u Λ N a p).1).norm.pow 2)
      ?_ (((integrable_energy s p).const_mul _).const_mul _) ?_
    · refine Eventually.of_forall fun d => ?_
      filter_upwards [bound_ae s u Λ N] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact diff_sq _ _ _ ((le_add_of_nonneg_left (sq_nonneg _)).trans (hw d p))
        ((le_add_of_nonneg_left (sq_nonneg _)).trans (hw a p))
    · refine Eventually.of_forall fun w => ?_
      have ht := (((hc (s.q w)).continuousAt (x := a)).tendsto.sub_const
        (splitNormal N (s.q w) u Λ a p)).norm.pow 2
      simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using ht
  simp only [integral_zero,← he] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

#print axioms output_zero
#print axioms output_graph
#print axioms continuous_output
end ADM.Quantum.KernelNorm
