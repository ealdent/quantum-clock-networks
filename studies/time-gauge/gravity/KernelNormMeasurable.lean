import KernelTraceNull
import InvariantVolumeGraphExact
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # From sampled polynomial amplitudes to measurable spatial fields

The sampler itself carries no measurability assumption. A shrinking
smooth window recovers evaluation of each fixed local label from the
ordinary polynomial tests. Continuous fields are then reconstructed
measurably from a countable dense set of evaluations.
-/
noncomputable section
namespace ADM.Quantum.KernelNorm
open TorusSpace Wheeler MeasureTheory Filter TopologicalSpace HJ HJ.Oscillation
open scoped Topology
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 800000

private def boxMean (f : C(Point,ℝ)) :=
  (∫ a in (0:ℝ)..2 * Real.pi, ∫ b in (0:ℝ)..2 * Real.pi, ∫ c in (0:ℝ)..2 * Real.pi,
    f ![a,b,c]) / (2 * Real.pi)^3

private theorem boxMean_cont : Continuous boxMean := by
  have hc : Continuous (fun p : (C(Point,ℝ) × ℝ) × ℝ =>
      ∫ c in (0:ℝ)..2 * Real.pi, p.1.1 ![p.1.2,p.2,c]) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h : Continuous (fun t : ((C(Point,ℝ) × ℝ) × ℝ) × ℝ =>
        (![t.1.1.2,t.1.2,t.2] : Point)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    unfold Function.uncurry
    exact (continuous_fst.fst.fst).eval h
  have hb : Continuous (fun p : C(Point,ℝ) × ℝ =>
      ∫ b in (0:ℝ)..2 * Real.pi, ∫ c in (0:ℝ)..2 * Real.pi, p.1 ![p.2,b,c]) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hc
  unfold boxMean
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hb

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem field_measurable {X : Type} [TopologicalSpace X] [Nonempty X]
    [SecondCountableTopology X] [PolishSpace C(X,ℝ)]
    (u : C(X,ℝ) → ℝ) (hu : Continuous u)
    (F : Ω → C(X,ℝ)) (h : ∀ x, AEMeasurable (fun w => F w x) μ) :
    AEMeasurable (fun w => u (F w)) μ := by
  letI := borel C(X,ℝ)
  haveI : BorelSpace C(X,ℝ) := ⟨rfl⟩
  let e : C(X,ℝ) → ℕ → ℝ := fun g n => g (denseSeq X n)
  have ec : Continuous e := by
    apply continuous_pi
    intro n
    exact continuous_eval_const _
  have ei : Function.Injective e := by
    intro a b he
    have eq := (denseRange_denseSeq X).equalizer a.continuous b.continuous he
    exact DFunLike.ext' eq
  have hm : AEMeasurable F μ :=
    (ec.measurableEmbedding ei).aemeasurable_comp_iff.mp
      (aemeasurable_pi_iff.mpr fun n => h (denseSeq X n))
  exact hu.measurable.comp_aemeasurable hm

private def lifted (f : R) : C(Point,ℝ) := ⟨fun x => eval x f, (smooth _).continuous⟩

private theorem boxMean_eval (f : R) : boxMean (lifted f) = avg f := (avg_apply f).symm

theorem measurable_mean (f : Ω → R) (h : ∀ x, AEMeasurable (fun w => eval x (f w)) μ) :
    AEMeasurable (fun w => avg (f w)) μ := by
  simp_rw [← boxMean_eval]
  exact field_measurable boxMean boxMean_cont (fun w => lifted (f w)) h

theorem windows (x : Point) :
    ∃ f : ℕ → R, ∀ g : R, Tendsto (fun n => avg (g * f n)) atTop (𝓝 (eval x g)) := by
  obtain ⟨d,_,hd,h₀⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose f hf using fun n => TorusSpace.KernelControl.window x (Metric.ball_mem_nhds x (hd n))
  refine ⟨f,fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp
    ((smooth g).continuous.continuousAt (x := x)) (ε/2) (half_pos hε)
  filter_upwards [h₀.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (TorusSpace.KernelControl.mean_bound (hf n).nonneg
    (hf n).unit g _ (ε/2) ?_) (half_lt_self hε)
  intro y hy
  obtain ⟨b,hb',he⟩ := (hf n).localize y hy
  rw [← he,← Real.dist_eq]
  exact (hb ((Metric.mem_ball.mp hb').trans hn)).le

variable (s : Sampling μ)

theorem measurable_wave (p : Wave) :
    AEMeasurable (fun w => p.val (s.q w)) μ := (s.mem p).1.aemeasurable

theorem measurable_scalar {f : Q → ℝ} (h : KernelTrace.Scalar f) :
    AEMeasurable (fun w => f (s.q w)) μ := by
  obtain ⟨p,hp⟩ := h.wave
  simpa only [Function.comp_def,hp,Complex.ofReal_re] using
    Complex.continuous_re.measurable.comp_aemeasurable (measurable_wave s p)

theorem measurable_local (a : L) (x : Point) :
    AEMeasurable (fun w => eval x (region.read (s.q w) a)) μ := by
  obtain ⟨f,hf⟩ := windows x
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n w => avg (region.read (s.q w) a * f n)) ?_
    (Eventually.of_forall fun w => hf _)
  intro n
  simpa only [map_mul,Region.read_const] using
    measurable_scalar s (KernelTrace.Scalar.avg (a * region.constant (f n)))

theorem measurable_field {f : Q → R} (h : KernelTrace.LocalSum f) (x : Point) :
    AEMeasurable (fun w => eval x (f (s.q w))) μ := by
  induction h with
  | read a => exact measurable_local s a x
  | add _ _ h k => simp only [map_add]; exact h.add k
  | scale e _ h => simp only [map_smul,smul_eq_mul]; exact (measurable_scalar s e).mul h

theorem measurable_row {F : Q → Point → R} (h : KernelTrace.Rows F) (x y : Point) :
    AEMeasurable (fun w => eval y (F (s.q w) x)) μ := by
  induction h with
  | sep a b =>
    simp only [map_smul,smul_eq_mul]
    exact (measurable_field s a x).mul (measurable_field s b y)
  | add _ _ h k => simp only [map_add]; exact h.add k
  | scale e _ h => simp only [map_smul,smul_eq_mul]; exact (measurable_scalar s e).mul h

#print axioms measurable_mean
#print axioms measurable_local
#print axioms measurable_row
end ADM.Quantum.KernelNorm
