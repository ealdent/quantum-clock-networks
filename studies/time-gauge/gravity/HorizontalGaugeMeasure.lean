import HorizontalGaugeBlocks

/-! # A fixed nonzero spatial response on every nonzero vector -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice.Pair
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}

theorem mass_integrable (x : Lp ℂ 2 μ) : Integrable (fun z => ‖x z‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (p:=2) (by simpa using Lp.memLp x) (by decide)

namespace Blocks
variable (d : Blocks Ω E)

/-- No integrability condition on the chart coordinates is needed.
A cutoff and its derivative are controlled jointly with the acceleration. -/
def Observed (μ : Measure Ω) (B : Ω → ℝ) : Prop :=
  (∀ᵐ z ∂μ, d.Regular B z) ∧ (∃ C, ∀ᵐ z ∂μ, d.Control C z) ∧
    (∀ j, Measurable (d.test j)) ∧ (∀ j, AEStronglyMeasurable (d.response j) μ)

def current (j : ℕ) (x : Lp ℂ 2 μ) : ℝ := ∫ z, d.response j z * ‖x z‖^2 ∂μ

def payment (B : Ω → ℝ) (x : Lp ℂ 2 μ) : ℝ := ∫ z, d.limitValue B z * ‖x z‖^2 ∂μ

variable {d} {B : Ω → ℝ}

theorem Observed.paid (h : d.Observed μ B) (x : Lp ℂ 2 μ) :
    Tendsto (fun j => d.current j x) atTop (𝓝 (d.payment B x)) ∧
    (x ≠ 0 → 0 < d.payment B x) := by
  obtain ⟨C,hC⟩ := h.2.1
  let F (j : ℕ) (z : Ω) := d.response j z * ‖x z‖^2
  let f (z : Ω) := d.limitValue B z * ‖x z‖^2
  have hi := mass_integrable x
  have hm (j : ℕ) : AEStronglyMeasurable (F j) μ :=
    (h.2.2.2 j).mul hi.aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ z ∂μ, ‖F j z‖ ≤ (1 + C + C) * ‖x z‖^2 := by
    filter_upwards [hC] with z hz
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖x z‖)]
    exact mul_le_mul_of_nonneg_right (d.response_bound hz j) (sq_nonneg _)
  have hl : ∀ᵐ z ∂μ, Tendsto (fun j => F j z) atTop (𝓝 (f z)) := by
    filter_upwards [h.1] with z hz
    exact (d.response_limit hz).mul_const _
  refine ⟨tendsto_integral_of_dominated_convergence _ hm (hi.const_mul (1+C+C)) hb hl,?_⟩
  intro hx
  have hf : Integrable f μ := by
    refine (hi.const_mul (1+C+C)).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_
    filter_upwards [hl,ae_all_iff.mpr hb] with z hz he
    exact le_of_tendsto hz.norm (Eventually.of_forall he)
  have hp : 0 ≤ᵐ[μ] f := by
    filter_upwards [h.1] with z hz
    exact mul_nonneg (d.positive hz).le (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
  intro he
  apply hx
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp hf).mp he.symm,h.1] with z hz hg
  have hs : ‖x z‖^2 = 0 := (mul_eq_zero.mp hz).resolve_left (d.positive hg).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)

namespace Observed
variable (h : d.Observed μ B)

include h in
private theorem mem (j : ℕ) (x : Lp ℂ 2 μ) :
    MemLp (fun z => (d.test j z : ℂ) * x z) 2 μ := by
  apply (Lp.memLp x).of_le_mul (c:=d.δ j / 2)
    ((h.2.2.1 j).complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
  exact Eventually.of_forall fun z => by
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (d.test_small j z) (norm_nonneg _)

private def raw (h : d.Observed μ B) (j : ℕ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun x := (h.mem j x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(h.mem j (x+y)).coeFn_toLp,Lp.coeFn_add x y,
      Lp.coeFn_add ((h.mem j x).toLp _) ((h.mem j y).toLp _),
      (h.mem j x).coeFn_toLp,(h.mem j y).coeFn_toLp] with z e a b c d
    simp only [e,a,b,c,d,Pi.add_apply,mul_add]
  map_smul' v x := by
    apply Lp.ext
    filter_upwards [(h.mem j (v • x)).coeFn_toLp,Lp.coeFn_smul v x,
      Lp.coeFn_smul v ((h.mem j x).toLp _),(h.mem j x).coeFn_toLp] with z a b c e
    simp only [e,a,b,c,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

def op (h : d.Observed μ B) (j : ℕ) : Op (Lp ℂ 2 μ) :=
  (h.raw j).mkContinuous (d.δ j / 2) (by
    intro x
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(h.mem j x).coeFn_toLp] with z e
    change ‖(h.mem j x).toLp _ z‖ ≤ _
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (d.test_small j z) (norm_nonneg _))

theorem reads (h : d.Observed μ B) (j : ℕ) :
    Reads (h.op j) (d.test j) := fun x => (h.mem j x).coeFn_toLp

theorem bound (h : d.Observed μ B) (j : ℕ) : ‖h.op j‖ ≤ d.δ j / 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos (d.scale j).1).le
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.reads j x] with z e
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (d.test_small j z) (norm_nonneg _)

theorem small (h : d.Observed μ B) : Tendsto h.op atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun j => norm_nonneg _) h.bound (by simpa using d.small.div_const 2)

theorem self (h : d.Observed μ B) (j : ℕ) : IsSelfAdjoint (h.op j) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪h.op j x,y⟫_ℂ = ⟪x,h.op j y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.reads j x,h.reads j y] with z a b
  simp only [a,b,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

end Observed
end Blocks
#print axioms Blocks.Observed.paid
#print axioms Blocks.Observed.reads
#print axioms Blocks.Observed.bound
#print axioms Blocks.Observed.small
#print axioms Blocks.Observed.self
end ADM.MovingGauge.Horizontal
