import Frontiers.path_capacity.extensions.PathSampling

/-! In fixed finite dimension, the attainable information values
on continuous paths are exactly those attainable by short lists.
Prior distributions can have atoms or diffuse components. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
variable {n d : ℕ} [NeZero d] {L z : ℝ}

theorem insert_list (P : Ensemble (n+1) (Fin d)) {p : Fin (n+1) → ℝ}
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    letI := probability (dates n) hp sp
    ∃ R : Source Interval d, R.sample (dates n) = P ∧
      (∀ v, R.budget v ↔ PathCode.cost P ≤ v) ∧
      R.information (tickets (dates n) p) = P.chi hp := by
  letI := probability (dates n) hp sp
  obtain ⟨R,e,_,h⟩ := realize P
  refine ⟨R,e,h,?_⟩
  rw [R.finite_prior _ hp sp,e]

def attainable (d : ℕ) [NeZero d] (L z : ℝ) : Prop :=
  ∃ (R : Source Interval d) (μ : Measure Interval) (_ : IsProbabilityMeasure μ),
    R.budget L ∧ R.information μ = z

def listed (d k : ℕ) (L z : ℝ) : Prop :=
  ∃ (m : ℕ), m+1 ≤ k ∧ ∃ (P : Ensemble (m+1) (Fin d)) (p : Fin (m+1) → ℝ)
    (hp : ∀ i, 0 < p i), (∑ i, p i = 1) ∧ PathCode.cost P ≤ L ∧ P.chi hp = z

theorem from_list (P : Ensemble (n+1) (Fin d)) {p : Fin (n+1) → ℝ}
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (l : PathCode.cost P ≤ L) :
    attainable d L (P.chi hp) := by
  obtain ⟨R,_,h,k⟩ := insert_list P hp sp
  exact ⟨R,_,probability (dates n) hp sp,(h _).mpr l,k⟩

theorem list_suffices {k : ℕ} (a : listed d k L z) : attainable d L z := by
  obtain ⟨_,_,P,_,hp,sp,l,e⟩ := a
  exact e ▸ from_list P hp sp l

theorem values : attainable d L z ↔ listed d (d^2+1) L z := by
  refine ⟨?_,list_suffices⟩
  rintro ⟨R,μ,b,h,rfl⟩
  obtain ⟨m,b,t,p,hp,_,sp,_,_,l,e⟩ := R.reduce μ h
  exact ⟨m,b,R.sample t,p,hp,sp,l,e⟩

theorem change_carrier (a : attainable d L z) :
    ∃ k : ℕ, k+1 ≤ d^2+1 ∧ ∃ y : ℝ, z ≤ y ∧ attainable (k+1) L y ∧
      ∃ (x : SignalLab.Vectors (k+1) (k+1)) (u : SignalLab.Units x)
        (p : Fin (k+1) → ℝ) (hp : ∀ i, 0 < p i),
        (∀ i j, (x i j).im = 0) ∧ (∑ i, p i = 1) ∧
        PathCode.cost (pureSignals u) ≤ L ∧ (pureSignals u).chi hp = y := by
  obtain ⟨R,μ,b,h,rfl⟩ := a
  obtain ⟨k,t,x,u,p,hp,r,sp,l,e⟩ := R.real_list μ h
  exact ⟨k,t,_,e,from_list _ hp sp l,x,u,p,hp,r,sp,l,rfl⟩

end
end PathMoments
