import MovingGaugeDual

/-! # Local absolute continuity for a limit of independent Gaussian blocks -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure E} {O : Set E} {K : E → H} {J M B : ℝ}

/-- Approximate the Hilbert inclusion by finite white blocks. The unshifted
complement can include any independent random parameters. -/
structure Series (μ : Measure E) (j : H →L[ℝ] E) (J : ℝ) where
  W : ℕ → Window μ H J
  limit : ∀ u, Tendsto (fun n => (W n).L ((W n).R u)) atTop (𝓝 (j u))

def imageLaw (μ : Measure E) (O : Set E) (j : H →L[ℝ] E) (K : E → H) :=
  Measure.map (fun x => x+j (K x)) (μ.restrict O)

variable [IsFiniteMeasure μ] {j : H →L[ℝ] E}

instance : IsFiniteMeasure (imageLaw μ O j K) := by
  unfold imageLaw
  infer_instance

theorem Series.limit_dual (G : Series μ j J) {d : ℝ} (hk : Measurable K)
    (hw : ∀ n, ∀ {f : E → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, ‖f x‖ ≤ C) → ∀ t : ℝ,
      2*t * (∫ x in O, f ((G.W n).corrected K x) ∂μ) ≤
        price B d * (∫ x, f x^2 ∂μ) + t^2) :
    Dual μ (imageLaw μ O j K) (price B d) := by
  intro f hf C hc t
  have hm : Measurable (fun x => x + j (K x)) :=
    measurable_id.add (j.continuous.measurable.comp hk)
  unfold imageLaw
  rw [integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  have hlim := tendsto_integral_of_dominated_convergence (μ:=μ.restrict O)
    (F:=fun n x => f ((G.W n).corrected K x)) (f:=fun x => f (x+j (K x)))
    (fun _ => C) (fun n =>
      (hf.measurable.comp ((G.W n).corrected_measurable hk)).aestronglyMeasurable)
    (integrable_const C) (fun _ => Eventually.of_forall fun _ => hc _)
    (Eventually.of_forall fun x => hf.continuousAt.tendsto.comp ((G.limit (K x)).const_add x))
  exact le_of_tendsto (hlim.const_mul (2*t))
    (Eventually.of_forall fun n => hw n hf.measurable hc t)

theorem Series.dual (G : Series μ j J) (h : Small O K B M) (hd : M^2*J < 1) :
    Dual μ (imageLaw μ O j K) (price B (M^2*J)) := by
  exact G.limit_dual h.measurable fun n _ hf _ hc t => (G.W n).bound h hd hf hc t

theorem Series.ac (G : Series μ j J) (h : Small O K B M) (hd : M^2*J < 1) :
    imageLaw μ O j K ≪ μ :=
  (G.dual h hd).ac (price_pos B hd).le

theorem Series.event (G : Series μ j J) (h : Small O K B M) (hd : M^2*J < 1)
    {A : Set E} (ha : MeasurableSet A) :
    (imageLaw μ O j K).real A ^ 2 ≤ price B (M^2*J) * μ.real A :=
  (G.dual h hd).event (price_pos B hd).le ha

#print axioms Series.dual
#print axioms Series.ac
#print axioms Series.event
end ADM.MovingGauge
