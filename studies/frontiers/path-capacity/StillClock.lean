import Frontiers.path_capacity.extensions.InvariantClock

/-! With a local invariant reader a pure orbit is possible exactly in the zero-spread case. No conclusion about joint relational measurements follows. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable {C : Clock d} {μ : Measure Interval} [IsProbabilityMeasure μ]

def autonomous (C : Clock d) (μ : Measure Interval) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R : Joint C J) (D : Reader J),
    supplies R D μ ∧ invariant R D

theorem still (h : C.spread = 0) (i) (hi : 0 < C.p i) : C.energy i = C.mean := by
  have z : C.variance = 0 := by
    rw [← Real.sq_sqrt C.variance_pos]
    change C.spread^2 = 0
    rw [h];norm_num
  have r := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (C.pos j) (sq_nonneg (C.energy j-C.mean)))).mp z i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp r).resolve_left hi.ne'))

theorem same_ray (h : C.spread = 0) (t s : Interval) :
    C.source.state t = C.source.state s := by
  ext i j
  rw [C.cell,C.cell]
  rcases (C.pos i).eq_or_lt with a|a
  · simp [← a]
  rcases (C.pos j).eq_or_lt with b|b
  · simp [← b]
  simp [still h i a,still h j b]

omit [IsProbabilityMeasure μ] in
theorem trivial_average (h : C.spread = 0) : C.quiet (C.source.average μ) := by
  intro i j ne
  rw [C.average_cell]
  rcases (C.pos i).eq_or_lt with a|a
  · simp [← a]
  rcases (C.pos j).eq_or_lt with b|b
  · simp [← b]
  exact (ne ((still h i a).trans (still h j b).symm)).elim

theorem autonomous_iff : autonomous C μ ↔ C.spread = 0 := by
  constructor
  · rintro ⟨J,e,f,R,D,h,k⟩
    exact only_zero R D h k
  intro h
  have q := trivial_average (μ := μ) h
  refine ⟨C.active,inferInstance,inferInstance,source C,detector C μ q,possible q,?_⟩
  intro s _ a b ne
  obtain ⟨i,ei,pi⟩ := C.represents a
  obtain ⟨j,ej,pj⟩ := C.represents b
  exact (ne (congrArg Neg.neg (ei.symm.trans
    ((still h i pi).trans ((still h j pj).symm.trans ej))))).elim

theorem silent [NeZero d] (h : autonomous C μ) :
    (∀ s t, C.source.state s = C.source.state t) ∧ C.source.information μ = 0 := by
  have u := autonomous_iff.mp h
  have same := same_ray u
  have e : C.source.average μ = C.source.state start := by
    ext i j
    simp only [PathMoments.Source.average,Matrix.of_apply]
    rw [integral_congr_ae (g := fun _ => C.source.state start i j)
      (Filter.Eventually.of_forall (fun t => by rw [same t start]))]
    simp
  refine ⟨same,?_⟩
  rw [PathMoments.Source.information]
  simp only [C.pure,integral_zero,sub_zero]
  exact (SignalLab.congr_entropy e _ _).trans (C.pure start)

end
end RemoteTime
