import Frontiers.path_capacity.extensions.PathReduction

/-! Atomic priors realize a finite list exactly on a continuous path.
A uniform bound on the angle per unit interval controls every partition. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode
open scoped MatrixOrder ComplexOrder ENNReal
noncomputable section

variable {T : Type} [MeasurableSpace T] {n d : ℕ}

def tickets (t : Fin n → T) (p : Fin n → ℝ) : Measure T :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (t i)

variable (t : Fin n → T) {p : Fin n → ℝ}

theorem probability (h : ∀ i, 0 < p i) (s : ∑ i, p i = 1) :
    IsProbabilityMeasure (tickets t p) := by
  rw [isProbabilityMeasure_iff,tickets,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (h i).le),s,
    ENNReal.ofReal_one]

variable [MeasurableSingletonClass T]

theorem integral_tickets (h : ∀ i, 0 < p i) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : T → E) :
    (∫ x, f x ∂tickets t p) = ∑ i, p i • f (t i) := by
  rw [tickets,integral_finset_sum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h _).le]

theorem Source.finite_prior [TopologicalSpace T] [CompactSpace T] [LinearOrder T]
    [OpensMeasurableSpace T] [NeZero d] (R : Source T d)
    (h : ∀ i, 0 < p i) (s : ∑ i, p i = 1) :
    letI := probability t h s
    R.information (tickets t p) = (R.sample t).chi h := by
  letI := probability t h s
  symm
  apply R.preserve
  · apply Matrix.ext
    intro i j
    simp only [Ensemble.mix,Matrix.sum_apply,smul_apply,smul_eq_mul,average,of_apply,
      integral_tickets t h,Complex.real_smul,sample,Function.comp_apply]
  · rw [integral_tickets t h]
    simp only [smul_eq_mul]

abbrev Interval := Set.Icc (0:ℝ) 1

theorem Source.speed (R : Source Interval d) {L : ℝ} (a : 0 ≤ L)
    (h : ∀ x y : Interval, x ≤ y →
      arccos (root (R.state x) (R.state y)) ≤ L * (y.val - x.val)) :
    R.budget L := by
  intro m u hu
  let f := fun i => (u i).val
  have b := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  calc
    cost (R.sample u) ≤ ∑ i : Fin m, L * (f i.succ - f i.castSucc) :=
      sum_le_sum fun i _ => h _ _ (hu (Fin.castSucc_lt_succ i)).le
    _ = L * (f (Fin.last m) - f 0) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]
      congr 1
      linarith
    _ ≤ L := mul_le_of_le_one_right a (by
      change (u (Fin.last m)).val - (u 0).val ≤ 1
      linarith [(u 0).property.1,(u (Fin.last m)).property.2])

end
end PathMoments
