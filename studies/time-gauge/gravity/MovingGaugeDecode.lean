import MovingGaugeObserved

/-! # Recovering a volume factor from the angular statistic

The reconstruction takes only the difference observations. It does not
require access to the latent diffeomorphism or its derivative. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {ν ρ : Measure X}
    {c : ℝ}

def angular (Y : ℕ → X → ℝ) (v : X) : ℝ :=
  liminf (stat (fun n => Y n v)) atTop

def fraction (ν : Measure X) (c : ℝ) (Y : ℕ → X → ℝ) : ℝ :=
  c / (c + ν.real {v | angular Y v < 1})

theorem fraction_bound (hc : 0 < c) (Y : ℕ → X → ℝ) :
    ‖fraction ν c Y‖ ≤ 1 := by
  unfold fraction
  have hp := measureReal_nonneg (μ:=ν) (s:={v | angular Y v < 1})
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hp)

theorem fraction_measurable [SFinite ν] {Y : ℕ → Ω → X → ℝ}
    (hy : ∀ n, Measurable (Function.uncurry (Y n))) :
    Measurable (fun z => fraction ν c (fun n => Y n z)) := by
  have hm : Measurable (fun p : Ω × X => angular (fun n => Y n p.1) p.2) := by
    apply Measurable.liminf
    intro k
    exact measurable_const.mul (Finset.measurable_sum _ fun n _ => (hy n).pow_const 2)
  have hh := measurable_measure_prodMk_left (ν:=ν)
    (measurableSet_lt hm (measurable_const (a:=(1:ℝ))))
  exact measurable_const.div (measurable_const.add hh.ennreal_toReal)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [FiniteDimensional ℝ X]
    [ν.IsAddHaarMeasure]

theorem fraction_eq {Y : ℕ → X → ℝ} {C : X → ℝ}
    (hc : 0 < c) (hm : ν.real {v | C v < 1} = c)
    (J : X →L[ℝ] X) (hj : J.det ≠ 0)
    (hy : ∀ᵐ v ∂ν, Tendsto (stat (fun n => Y n v)) atTop (𝓝 (C (J v)))) :
    fraction ν c Y = |J.det| / (1+|J.det|) := by
  have he : {v | angular Y v < 1} =ᵐ[ν] J ⁻¹' {v | C v < 1} := by
    filter_upwards [hy] with v hv
    change (angular Y v < 1) = (C (J v) < 1)
    rw [angular,hv.liminf_eq]
  have hp : 0 < |J.det| := abs_pos.mpr hj
  unfold fraction
  rw [measureReal_congr he,measureReal_def,ν.addHaar_preimage_continuousLinearMap
    (show LinearMap.det J.toLinearMap ≠ 0 from hj),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,hm]
  change c / (c + |J.det⁻¹| * c) = _
  rw [abs_inv]
  field_simp
  exact add_comm _ _

def shrink (n : ℕ) (x : X) := (1 / ((n:ℝ) + 1)) • x

/-- Use an absolutely continuous averaging law concentrated at successively
smaller distances from zero. -/
def decode (ν ρ : Measure X) (c : ℝ) (Y : ℕ → X → X → ℝ) : ℝ :=
  liminf (fun n => ∫ x, fraction ν c (fun i => Y i (shrink n x)) ∂ρ) atTop

variable [IsProbabilityMeasure ρ]

theorem decode_measurable {Y : ℕ → Ω → X → X → ℝ}
    (hy : ∀ n, Measurable (fun p : (Ω × X) × X => Y n p.1.1 p.1.2 p.2)) :
    Measurable (fun z => decode ν ρ c (fun n => Y n z)) := by
  refine Measurable.liminf (f:=fun n z => ∫ x, fraction ν c
    (fun i => Y i z (shrink n x)) ∂ρ) ?_
  intro n
  have hs : Measurable (shrink (X:=X) n) := by
    unfold shrink
    fun_prop
  have hm : Measurable (fun p : (Ω × X) × X => ((p.1.1,shrink n p.1.2),p.2)) :=
    ((measurable_fst.fst).prodMk (hs.comp measurable_fst.snd)).prodMk measurable_snd
  have hf : Measurable (fun p : Ω × X => fraction ν c
      (fun i => Y i p.1 (shrink n p.2))) :=
    fraction_measurable (Ω:=Ω × X) (ν:=ν) (c:=c)
      (Y:=fun i p v => Y i p.1 (shrink n p.2) v) (fun i => (hy i).comp hm)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=ρ)).measurable

theorem decode_eq {Y : ℕ → X → X → ℝ} {C : X → ℝ}
    (hy : ∀ n, Measurable (Function.uncurry (Y n)))
    (hc : 0 < c) (hm : ν.real {v | C v < 1} = c) (hr : ρ ≪ ν)
    (J : X → X →L[ℝ] X) (hj : ∀ x, (J x).det ≠ 0)
    (hcont : ContinuousAt (fun x => |(J x).det| / (1+|(J x).det|)) 0)
    (h : ∀ᵐ x ∂ν, ∀ᵐ v ∂ν, Tendsto (stat (fun n => Y n x v)) atTop (𝓝 (C (J x v)))) :
    decode ν ρ c Y = |(J 0).det| / (1+|(J 0).det|) := by
  have hs (n : ℕ) : Measure.QuasiMeasurePreserving (shrink n) ρ ν :=
    (ν.quasiMeasurePreserving_smul (show 1 / ((n:ℝ)+1) ≠ 0 by positivity)).mono_left hr
  have he : ∀ᵐ x ∂ν, fraction ν c (fun n => Y n x) = |(J x).det|/(1+|(J x).det|) := by
    filter_upwards [h] with x hx
    exact fraction_eq hc hm _ (hj x) hx
  have hall : ∀ᵐ x ∂ρ, ∀ n, fraction ν c (fun i => Y i (shrink n x)) =
      |(J (shrink n x)).det|/(1+|(J (shrink n x)).det|) :=
    ae_all_iff.mpr fun n => (hs n).ae he
  have ht := tendsto_integral_of_dominated_convergence (μ:=ρ)
    (F:=fun n x => fraction ν c (fun i => Y i (shrink n x)))
    (f:=fun _ => |(J 0).det| / (1+|(J 0).det|)) (fun _ => (1:ℝ))
    (fun n => ((fraction_measurable hy).comp (hs n).measurable).aestronglyMeasurable)
    (integrable_const 1) (fun _ => Eventually.of_forall fun _ => fraction_bound hc _)
    (hall.mono fun x hx => by
      have hz : Tendsto (fun n => shrink n x) atTop (𝓝 0) := by
        simpa only [shrink,zero_smul] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const x)
      exact (hcont.tendsto.comp hz).congr fun n => (hx n).symm)
  simpa [decode] using ht.liminf_eq

#print axioms fraction_eq
#print axioms decode_eq
#print axioms decode_measurable
end ADM.MovingGauge
