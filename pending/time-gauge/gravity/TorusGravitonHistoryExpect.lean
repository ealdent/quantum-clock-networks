import TorusGravitonHistoryLaw

/-! # Integration against a finite clock kernel -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

namespace Experiment
variable {q : Experiment} {μ : Measure ℝ} {g : ℝ × ℝ → ℝ} {M : ℝ}


def value (q : Experiment) (g : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, q.p t i * g (t,q.out i)

def tail (q : Experiment) (ε t : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ε ≤ |q.out i - t|), q.p t i

theorem Valid.value_meas (v : Valid q) (hg : Measurable g) :
    Measurable (q.value g) := by
  unfold value
  exact Finset.measurable_sum _ fun i _ =>
    (v.meas i).mul (hg.comp (measurable_id.prodMk measurable_const))

theorem Valid.value_bound (v : Valid q) (hb : ∀ x, |g x| ≤ M) (t : ℝ) :
    |q.value g t| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, q.p t i * M := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (v.nonneg t i)]
      exact mul_le_mul_of_nonneg_left (hb _) (v.nonneg t i)
    _ = M := by rw [← Finset.sum_mul,v.total,one_mul]

theorem Valid.integral [IsProbabilityMeasure μ] (v : Valid q)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ M) :
    (∫ x, g x ∂q.joint μ) = ∫ t, q.value g t ∂μ := by
  letI : IsProbabilityMeasure (q.joint μ) := v.joint_probability
  have hi : Integrable g (q.joint μ) := (integrable_const M).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hj (i : Fin q.n) (_ : i ∈ Finset.univ) :
      Integrable (fun t => q.p t i * g (t,q.out i)) μ := by
    have hm : Measurable (fun t => g (t,q.out i)) := hg.comp (measurable_id.prodMk measurable_const)
    refine (integrable_const M).mono' ((v.meas i).mul hm).aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (v.nonneg t i)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (v.bound t i)).trans (hb _)
  unfold joint at hi ⊢
  unfold value
  rw [integral_sum_measure hi,tsum_fintype,integral_finset_sum _ hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : Measurable (fun t : ℝ => (t,q.out i)) := measurable_id.prodMk measurable_const
  rw [integral_map hp.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (v.meas i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (v.nonneg t i),smul_eq_mul]

theorem Valid.expectation_error (v : Valid q) (hb : ∀ x, |g x| ≤ M)
    (hδ : 0 < δ) (hl : ∀ y, |y-t| < ε → |g (t,y)-g (t,t)| < δ) :
    |q.value g t - g (t,t)| ≤ δ + 2*M*q.tail ε t := by
  have he : q.value g t - g (t,t) =
      ∑ i, q.p t i * (g (t,q.out i)-g (t,t)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,v.total,one_mul,value]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hp (i : Fin q.n) :
      |q.p t i * (g (t,q.out i)-g (t,t))| ≤
        q.p t i * δ + if ε ≤ |q.out i - t| then 2*M*q.p t i else 0 := by
    rw [abs_mul,abs_of_nonneg (v.nonneg t i)]
    split_ifs with h
    · have hle : |g (t,q.out i)-g (t,t)| ≤ 2*M :=
        (abs_sub _ _).trans (by linarith [hb (t,q.out i),hb (t,t)])
      refine (mul_le_mul_of_nonneg_left hle (v.nonneg t i)).trans ?_
      rw [mul_comm]
      exact le_add_of_nonneg_left (mul_nonneg (v.nonneg t i) hδ.le)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hl _ (lt_of_not_ge h)).le (v.nonneg t i)
  refine (Finset.sum_le_sum (fun i _ => hp i)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,v.total,one_mul,← Finset.sum_filter,tail,
    Finset.mul_sum]

#print axioms Valid.integral
#print axioms Valid.expectation_error
end Experiment

end ADM.Quantum.Osgood.Pair.History
