import Frontiers.path_capacity.extensions.SelectionBudget

/-! Probability of a correct decision among successes. Any Borel date law in either class is allowed. The retained rate, measured over all attempts, constrains both classes together. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

/-- Unlabelled distribution *among* successful runs, at equal class priors. -/
def mixture (μ ν : Measure Interval) :=
  ENNReal.ofReal (1/2) • μ + ENNReal.ofReal (1/2) • ν

theorem ends : mixture (Measure.dirac start) (Measure.dirac finish) = balanced := by
  rw [balanced,tickets,Fin.sum_univ_two]
  rfl

variable (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (mixture μ ν) := by
  rw [isProbabilityMeasure_iff,mixture,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

variable {F G : CMat (Fin d)} {L x q : ℝ} {C : Clock d}

theorem witness (R : Source Interval d) (F : CMat (Fin d)) :
    ∃ a b : Interval, value F (R.average μ) ≤ value F (R.state a) ∧
      value F (R.state b) ≤ value F (R.average ν) := by
  obtain ⟨a,ha⟩ := exists_integral_le (sum_exists μ (value_cont R F))
  obtain ⟨b,hb⟩ := exists_le_integral (sum_exists ν (value_cont R F))
  rw [born_average] at ha hb
  exact ⟨a,b,ha,hb⟩

omit [IsProbabilityMeasure μ] in
theorem identity (R : Source Interval d) (e : F+G=1) :
    score (R.average μ) (R.average ν) F G = 1/2 +
      (value F (R.average μ) - value F (R.average ν))/2 := by
  have a : value F (R.average ν) + value G (R.average ν) = 1 := by
    rw [value,value,← Complex.add_re,← trace_add,← add_mul,e,one_mul,normalized,Complex.one_re]
  unfold score
  linarith only [a]

def bound (L x : ℝ) := 1/2 + L * gain x / 2

theorem constrained [NeZero d] (h : 0 < x) (v : x ≤ π/2) (k : spaced C x)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (C.source.average μ) (C.source.average ν) F G ≤ bound C.spread x := by
  obtain ⟨a,b,p,r⟩ := witness μ ν C.source F
  rw [identity μ ν _ e,bound]
  linarith only [p,r,resolution h v k f g e a b]

theorem upper [NeZero d] (lo : 0 ≤ L) (h : 0 < x) (v : x ≤ π/2)
    (k : x = L ∨ 1 ≤ q*(1+cos x)) (l : C.source.budget L)
    (ok : possibleAt C (mixture μ ν) q)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (C.source.average μ) (C.source.average ν) F G ≤ bound L x := by
  rcases k with rfl|k
  · rw [bound,gain,mul_div_cancel₀ _ h.ne']
    exact path_limit _ μ ν lo v l f g e
  refine (constrained μ ν h v (forced ok v k) f g e).trans ?_
  unfold bound
  gcongr
  · exact (gain_pos h v).le
  exact (C.length_iff L).mp l

end
end ChosenDate
