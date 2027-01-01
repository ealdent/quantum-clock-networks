import KernelNormMeasurable

/-! # Integrability and measurability in the original sampling class -/
noncomputable section
namespace ADM.Quantum.KernelNorm
open TorusSpace Wheeler MeasureTheory Filter HJ HJ.Oscillation KernelTrace
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

private theorem measurable_sum {ι : Type} [Fintype ι] (f : ι → Ω → ℝ)
    (h : ∀ i, AEMeasurable (f i) μ) : AEMeasurable (fun w => ∑ i, f i w) μ := by
  have he := Finset.aemeasurable_sum (f := f) Finset.univ (fun i _ => h i)
  simpa only [← Finset.sum_apply] using he

theorem measurable_kinetic (N : R) (d : Point) (p : Poly L) :
    AEMeasurable (fun w => region.splitKinetic (s.q w) (kernel N) p d) μ := by
  unfold Region.splitKinetic
  refine measurable_sum _ fun i => measurable_mean _ fun x => ?_
  simp only [split_density]
  refine measurable_sum _ fun j => ?_
  exact (measurable_field s (LocalSum.symbol N i j) (x+d)).mul
    (measurable_row s (Rows.row p i j) x (x+d))

theorem measurable_splitH (N : R) (U : L) (d : Point) (p : Poly L) :
    AEMeasurable (fun w => region.splitH (s.q w) (kernel N) U p d) μ :=
  (measurable_kinetic s N d p).neg.add
    ((measurable_scalar s (Scalar.avg U)).mul (measurable_scalar s (Scalar.val p)))

variable (u : Interaction) (Λ : ℝ) (N : R)

theorem measurable_split (d : Point) (p : Wave) :
    AEMeasurable (fun w => splitNormal N (s.q w) u Λ d p) μ := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  simp only [splitNormal,Region.splitOperator_wave]
  have h (p : Poly L) :=
    Complex.continuous_ofReal.measurable.comp_aemeasurable
      (measurable_splitH s N (potentialDensity u Λ N) d p)
  exact (h a).add (aemeasurable_const.mul (h b))

theorem integrable_energy (p : Wave) : Integrable (fun w => energy (s.q w) p) μ := by
  haveI := s.finite_sampling
  obtain ⟨a,ha⟩ := energy_wave p
  have h := ((s.mem a).integrable (by norm_num)).re
  simpa only [ha,Complex.ofReal_re] using h

/-- A single integral for all lapses, split distances and interactions. -/
def cost (p : Wave) : ℝ := ∫ w, energy (s.q w) p ∂μ

theorem cost_nonneg (p : Wave) : 0 ≤ cost s p :=
  integral_nonneg (fun _ => energy_nonneg _ _)

theorem cost_smul (c : ℂ) (p : Wave) : cost s (c • p) = ‖c‖ ^ 2 * cost s p := by
  simp only [cost,energy_smul,integral_const_mul]

theorem cost_para (p r : Wave) :
    cost s (p+r) + cost s (p-r) = 2 * cost s p + 2 * cost s r := by
  unfold cost
  rw [← integral_add (integrable_energy s _) (integrable_energy s _),
    ← integral_const_mul, ← integral_const_mul,← integral_add
      ((integrable_energy s p).const_mul 2) ((integrable_energy s r).const_mul 2)]
  simp only [energy_add_sub]

theorem weight_bounded :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ w ∂μ, weight u Λ N (s.q w) ≤ c := by
  obtain ⟨a,ha⟩ := weight_wave u Λ N
  obtain ⟨c,hc⟩ := s.wave_bound a
  refine ⟨|c|+1,by positivity,?_⟩
  filter_upwards [hc] with w hw
  rw [ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _ _)] at hw
  exact hw.trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))

def factor : ℝ := (weight_bounded s u Λ N).choose

theorem factor_pos : 0 < factor s u Λ N := (weight_bounded s u Λ N).choose_spec.1

theorem bound_ae :
    ∀ᵐ w ∂μ, ∀ d p, ‖p.val (s.q w)‖^2 + ‖splitNormal N (s.q w) u Λ d p‖^2 ≤
      factor s u Λ N * energy (s.q w) p := by
  filter_upwards [(weight_bounded s u Λ N).choose_spec.2] with w hw
  intro d p
  exact (split_graph u Λ N _ d p).trans (mul_le_mul_of_nonneg_right hw (energy_nonneg _ _))

theorem split_mem (d : Point) (p : Wave) :
    MemLp (fun w => splitNormal N (s.q w) u Λ d p) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_split s u Λ N d p).aestronglyMeasurable).mpr ?_
  refine ((integrable_energy s p).const_mul (factor s u Λ N)).mono'
    ((measurable_split s u Λ N d p).aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [bound_ae s u Λ N] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hw d p)

#print axioms measurable_split
#print axioms integrable_energy
#print axioms cost_para
#print axioms bound_ae
#print axioms split_mem
end ADM.Quantum.KernelNorm
