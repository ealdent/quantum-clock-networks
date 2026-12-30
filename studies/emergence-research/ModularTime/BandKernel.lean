import ModularTime.BandSpectral

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


def skirt (e x : ℝ) := max 0 (1-x/e)
theorem skirt_cont (e : ℝ) : Continuous (skirt e) := by unfold skirt; fun_prop
def tip (e : ℝ) : TestFn := ⟨_,(skirt_cont e).comp continuous_subtype_val⟩

theorem tip_unit {e : ℝ} (h : 0 < e) (x : ↥Range) :
    0 ≤ tip e x ∧ tip e x ≤ 1 := by
  change 0 ≤ max 0 (1-x.val/e) ∧ max 0 (1-x.val/e) ≤ 1
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (div_nonneg x.property.1 h.le))⟩

theorem tip_norm {e : ℝ} (h : 0 < e) : ‖tip e‖ ≤ 1 ∧ ‖line*tip e‖ ≤ e := by
  constructor
  · apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    rw [Real.norm_of_nonneg (tip_unit h x).1]
    exact (tip_unit h x).2
  apply (ContinuousMap.norm_le _ h.le).mpr
  intro x
  change ‖x.val * tip e x‖ ≤ e
  rw [Real.norm_of_nonneg (mul_nonneg x.property.1 (tip_unit h x).1)]
  by_cases m : x.val ≤ e
  · exact (mul_le_of_le_one_right x.property.1 (tip_unit h x).2).trans m
  change x.val*max 0 (1-x.val/e) ≤ e
  rw [max_eq_left (sub_nonpos.mpr ((one_le_div h).mpr (le_of_not_ge m))),mul_zero]
  exact h.le

variable {H : E →L[ℂ] E}

namespace Eval

variable (F : Eval H) (v : E)

theorem atom_le {e : ℝ} (h : 0 < e) :
    (F.law v).real {0} ≤ (⟪v,F.run v (tip e)⟫_ℂ).re := by
  have w : Integrable (skirt e) (F.law v) := by
    refine Integrable.of_bound (skirt_cont e).aestronglyMeasurable 1 ?_
    filter_upwards [F.law_band v] with x b
    have z := tip_unit h ⟨x,b⟩
    exact (Real.norm_of_nonneg z.1).trans_le z.2
  have k := setIntegral_le_integral (s := {(0:ℝ)}) w
    (Eventually.of_forall (fun x => show 0 ≤ skirt e x from le_max_left _ _))
  rw [integral_singleton,show skirt e 0 = 1 by simp [skirt],smul_eq_mul,mul_one,
    F.law_int v (skirt_cont e)] at k
  exact k

theorem estimate (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ) (w : E)
    {e : ℝ} (h : 0 < e) :
    (F.law v).real {0} ≤ ‖v-H w‖ * ‖F.run v‖ + ‖w‖ * (‖F.run v‖ * e) := by
  obtain ⟨a,b⟩ := tip_norm h
  have c := ((F.run v).le_opNorm (tip e)).trans
    (mul_le_of_le_one_right (norm_nonneg _) a)
  have d := ((F.run v).le_opNorm (line*tip e)).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [F.run_mul] at d
  refine (F.atom_le v h).trans ?_
  calc
    _ = RCLike.re ⟪v-H w,F.run v (tip e)⟫_ℂ +
          RCLike.re ⟪w,H (F.run v (tip e))⟫_ℂ := by
            rw [inner_sub_left,s,RCLike.re_to_complex,RCLike.re_to_complex,Complex.sub_re]
            ring
    _ ≤ _ := add_le_add
      ((re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left c (norm_nonneg _)))
      ((re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _)))

theorem no_atom (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ)
    (y : ∀ u, H u = 0 → ⟪u,v⟫_ℂ = 0) : ∀ᵐ x ∂F.law v, x ≠ 0 := by
  have near (w : E) : (F.law v).real {0} ≤ ‖v-H w‖ * ‖F.run v‖ := by
    have t : Tendsto (fun e : ℝ => ‖v-H w‖*‖F.run v‖ + ‖w‖*(‖F.run v‖*e))
        (𝓝[>] 0) (𝓝 (‖v-H w‖*‖F.run v‖ + ‖w‖*(‖F.run v‖*0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.mul nhdsWithin_le_nhds))
    rw [mul_zero,mul_zero,add_zero] at t
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with e b
    exact F.estimate v s w b
  let C := {w : E | (F.law v).real {0} ≤ ‖v-w‖ * ‖F.run v‖}
  have k : Set.range H ⊆ C := by
    rintro _ ⟨w,rfl⟩
    exact near w
  have b : IsClosed C := isClosed_le continuous_const (by fun_prop)
  have a : v ∈ (LinearMap.ker H).orthogonal := fun u hu => y u hu
  rw [H.orthogonal_ker,← (ContinuousLinearMap.eq_adjoint_iff H H).mpr s] at a
  have m : (F.law v).real {0} ≤ ‖v-v‖ * ‖F.run v‖ := closure_minimal k b a
  rw [sub_self,norm_zero,zero_mul] at m
  rw [ae_iff,show {x : ℝ | ¬ x ≠ 0} = {0} by ext x; simp]
  exact (measureReal_eq_zero_iff (measure_ne_top (F.law v) _)).mp (le_antisymm m measureReal_nonneg)

end Eval

end Band
end ModularTime.Alarm

