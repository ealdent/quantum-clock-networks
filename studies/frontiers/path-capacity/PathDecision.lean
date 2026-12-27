import Frontiers.path_capacity.extensions.BinaryVariation

/-! Averaging over arbitrary date distributions cannot improve the best binary decision. The argument works for every continuous path in fixed finite dimension. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead
variable (R : Source Interval d)
    (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem value_cont (F : CMat (Fin d)) :
    Continuous (fun t => value F (R.state t)) := by
  unfold value trace
  apply Complex.continuous_re.comp
  exact continuous_finset_sum _ (fun i _ => (continuous_const.matrix_mul R.regular).matrix_elem i i)

theorem born_average (F : CMat (Fin d)) :
    (∫ t, value F (R.state t) ∂μ) = value F (R.average μ) := by
  let q := fun i j t => F i j * R.state t j i
  have c (i j) : Continuous (q i j) := continuous_const.mul (R.regular.matrix_elem j i)
  have h : Integrable (fun t => (F*R.state t).trace) μ :=
    sum_exists μ (continuous_finset_sum _ (fun i _ =>
      (continuous_const.matrix_mul R.regular).matrix_elem i i))
  unfold value
  refine (integral_re h).trans ?_
  simp only [trace,diag_apply,Matrix.mul_apply,Source.average,Matrix.of_apply]
  have a := exchange μ Set.univ q c
  simp only [Measure.restrict_univ,q,integral_const_mul] at a
  exact congrArg Complex.re a

theorem normalized : (R.average μ).trace = 1 := by
  change (∑ i, ∫ t, R.state t i i ∂μ) = 1
  rw [← integral_finset_sum _ (fun i _ => sum_exists μ (R.regular.matrix_elem i i))]
  change (∫ t, (R.state t).trace ∂μ) = 1
  simp [R.tr]

theorem path_limit [NeZero d] {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ π/2) (b : R.budget L)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (R.average μ) (R.average ν) F G ≤ 1/2 + sin L/2 := by
  have c := value_cont R F
  have p (y : Interval) : value F (R.average μ) ≤ value F (R.state y) + sin L := by
    have u := integral_mono (sum_exists μ c) (integrable_const _)
      (fun x => pointwise R lo hi b f g e x y)
    simpa [born_average] using u
  have w := integral_mono (integrable_const _) ((sum_exists ν c).add (integrable_const _)) p
  simp only [Pi.add_apply] at w
  rw [integral_add (sum_exists ν c) (integrable_const _),born_average] at w
  simp at w
  have a : value F (R.average ν) + value G (R.average ν) = 1 := by
    rw [value,value,← Complex.add_re,← trace_add,← add_mul,e,one_mul,normalized,Complex.one_re]
  unfold score
  linarith only [a,w]

end
end DateBit
