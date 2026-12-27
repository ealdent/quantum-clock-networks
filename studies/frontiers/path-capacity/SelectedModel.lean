import Frontiers.path_capacity.extensions.SelectedEndpoints

/-! A two-level clock at every budget 0 ≤ L ≤ x. The chosen measurement reads the bit only after a successful preparation. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

open Clock
variable {L x : ℝ}

/-- Use one fixed two-level Hamiltonian and choose the populations to meet the budget. -/
def model (L x : ℝ) : Clock 2 :=
  { pairClock (π*(L/(2*x))) with energy := ![0,2*x] }

theorem model_gap (L x : ℝ) : (model L x).energy 1 - (model L x).energy 0 = 2*x := by
  simp [model]

theorem product (lo : 0 ≤ L) (h : 0 < x) (b : L ≤ x) :
    (model L x).p 0 * (model L x).p 1 = (L/(2*x))^2 := by
  let r := π*(L/(2*x))
  have hi : r ≤ π/2 := by
    change π * (L/(2*x)) ≤ π/2
    have m : L/(2*x) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left m pi_pos.le]
  have s : (pairClock r).spread^2 = (pairClock r).p 0 * (pairClock r).p 1 * π^2 := by
    rw [spread,Real.sq_sqrt (variance_pos _)]
    simp [variance,mean,pairClock,Fin.sum_univ_two]
    ring
  rw [pair_spread r (by unfold r;positivity) hi] at s
  apply mul_right_cancel₀ (by positivity : π^2 ≠ 0)
  change (pairClock r).p 0 * (pairClock r).p 1 * π^2 = _
  rw [← s]
  unfold r
  ring

theorem full_cost (lo : 0 ≤ L) (h : 0 < x) (b : L ≤ x) : (model L x).spread = L := by
  have w : (model L x).variance = L^2 := by
    rw [← two_draws]
    simp only [Fin.sum_univ_two,sub_self,zero_div,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,zero_add,add_zero]
    rw [← neg_sub ((model L x).energy 1) ((model L x).energy 0),
      model_gap,mul_comm ((model L x).p 1),product lo h b]
    field_simp
    ring
  rw [spread,w,sqrt_sq lo]

theorem attained (lo : 0 ≤ L) (h : 0 < x) (b : L ≤ x) :
    score ((model L x).source.average (Measure.dirac start))
      ((model L x).source.average (Measure.dirac finish)) (Axis.yes x) (Axis.no x) =
    bound L x := by
  have u := Axis.endpoint x (model L x) (model_gap L x)
  rw [← Real.sqrt_mul ((model L x).pos 0),product lo h b,
    Real.sqrt_sq (by positivity)] at u
  rw [Axis.answer,Orbit.point,Orbit.point,Orbit.pure_state,Orbit.pure_state] at u
  have w (C : Clock 2) (t : Interval) : C.source.average (Measure.dirac t) = C.source.state t := by
    ext i j
    simp [Source.average]
  rw [w,w,u,bound,gain]
  ring

end
end ChosenDate
