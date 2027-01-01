import NormalWeakSequence

/-! # A quantitative lower bound for every probability law of finite volume readings -/
noncomputable section
namespace ADM.Quantum.NormalField.Weak
open TorusSpace Wheeler HJ Weight Shear MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {y : Ω → ℝ} {X : ℕ → Ω → ℝ}

def signalA (j : ℕ) (x : ℝ) := rate j ^ 2 * x * deriv (testA j) x
def signalB (j : ℕ) (x : ℝ) := coef fixed (frequencies.seq j) * deriv (testB j) x

theorem window_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hy : Measurable y) : Integrable (fun x => window (y x)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · exact (show Measurable (fun x => window (y x)) by unfold window; fun_prop).aestronglyMeasurable
  · exact .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_pos (window_pos _)]; exact window_le _

def mass (μ : Measure Ω) (y : Ω → ℝ) := ∫ z, window (y z) ∂μ

theorem mass_pos (μ : Measure Ω) [IsProbabilityMeasure μ] (hy : Measurable y) : 0 < mass μ y := by
  rw [mass,integral_pos_iff_support_of_nonneg (fun _ => (window_pos _).le)
    (window_integrable μ hy)]
  rw [show Function.support (fun z => window (y z)) = Set.univ by
    ext x; exact iff_of_true (window_pos _).ne' (Set.mem_univ _),measure_univ]
  exact zero_lt_one

theorem joint_bound (hy : Measurable y) (hX : ∀ j, Measurable (X j))
    (le : ∀ j, ∀ᵐ z ∂μ, |X j z| ≤ y z) (j : ℕ) :
    mass μ y ≤ (∫ z, signalA j (X j z) ∂μ) + ∫ z, signalB j (X j z) ∂μ := by
  have hm := window_integrable μ ((measurable_const (a:=zoom j)).mul (hX j))
  have a : Integrable (fun z => signalA j (X j z)) μ := by
    simp only [signalA,a_deriv]
    exact (window_integrable μ (hX j)).sub hm
  have b : Integrable (fun z => signalB j (X j z)) μ := by
    simp only [signalB,b_deriv]
    exact hm
  rw [mass,← integral_add a b]
  apply integral_mono_ae (window_integrable μ hy) (a.add b)
  filter_upwards [le j] with z hz
  simp only [Pi.add_apply,signalA,signalB,combined]
  exact window_mono hz

theorem no_estimate (hy : Measurable y) (hX : ∀ j, Measurable (X j))
    (le : ∀ j, ∀ᵐ z ∂μ, |X j z| ≤ y z) (C : ℝ) :
    ¬ ∀ j, (∫ z, signalA j (X j z) ∂μ) + (∫ z, signalB j (X j z) ∂μ) ≤ C * small j := by
  intro h
  have t : Tendsto (fun j => C * small j) atTop (𝓝 0) := by
    simpa only [mul_zero] using small_limit.const_mul C
  obtain ⟨j,hj⟩ := (t.eventually (gt_mem_nhds (mass_pos μ hy))).exists
  exact hj.not_ge ((joint_bound hy hX le j).trans (h j))

#print axioms window_integrable
#print axioms mass_pos
#print axioms joint_bound
#print axioms no_estimate
end ADM.Quantum.NormalField.Weak
