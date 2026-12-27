import Frontiers.path_capacity.extensions.PathNodes
import Frontiers.path_capacity.extensions.QubitStability

/-! A continuous path, an arbitrary probability measure and finite
output dimension. A length budget means every ordered partition fits.
No derivative, density of the prior or regular spacing is required. -/
namespace PathMoments.Source
open Real Matrix SignalInfo SignalRead MeasureTheory PathCode Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {T : Type} [TopologicalSpace T] [LinearOrder T] {d : ℕ}

def budget (R : Source T d) (L : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin (n+1) → T), StrictMono t → cost (R.sample t) ≤ L

variable [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  (μ : Measure T) [IsProbabilityMeasure μ] {L : ℝ}

/-- An exact ordered sample on the original path, with the same average
state, mean entropy and information. -/
theorem reduce [NeZero d] (R : Source T d) (h : R.budget L) :
    ∃ n : ℕ, n+1 ≤ d^2+1 ∧ ∃ (t : Fin (n+1) → T) (p : Fin (n+1) → ℝ)
      (hp : ∀ i, 0 < p i), StrictMono t ∧ (∑ i, p i = 1) ∧
      (R.sample t).mix p = R.average μ ∧
      (∑ i, p i * R.entropy (t i)) = (∫ x, R.entropy x ∂μ) ∧
      cost (R.sample t) ≤ L ∧ (R.sample t).chi hp = R.information μ := by
  obtain ⟨n,b,t,p,ht,hp,sp,e,f⟩ := R.nodes μ
  exact ⟨n,b,t,p,hp,ht,sp,e,f,h n t ht,R.preserve μ e f hp⟩

/-- If the carrier is free to change, the same length buys at least as
much information in a finite real pure ensemble. -/
theorem real_list [NeZero d] (R : Source T d) (h : R.budget L) :
    ∃ n : ℕ, n+1 ≤ d^2+1 ∧ ∃ (x : SignalLab.Vectors (n+1) (n+1))
      (u : SignalLab.Units x) (p : Fin (n+1) → ℝ) (hp : ∀ i, 0 < p i),
      (∀ i a, (x i a).im = 0) ∧ (∑ i, p i = 1) ∧ cost (pureSignals u) ≤ L ∧
      R.information μ ≤ (pureSignals u).chi hp := by
  obtain ⟨n,b,t,p,hp,_,sp,_,_,l,e⟩ := R.reduce μ h
  obtain ⟨x,u,r,s,j⟩ := shorter (R.sample t) hp sp
  exact ⟨n,b,x,u,p,hp,r,sp,s.trans l,e.ge.trans j⟩

variable (R : Source T 2)

theorem qubit (h : R.budget L) : R.information μ ≤ pairInfo (cos (usable L)) := by
  obtain ⟨_,_,t,_,hp,_,sp,_,_,l,e⟩ := R.reduce μ h
  exact e.ge.trans (PathQubit.ceiling (R.sample t) hp sp l)

theorem noisy (h : R.budget L) {w : ℝ} (a : 0 ≤ w)
    (b : PathQubit.ent (w^2) ≤ ∫ x, R.entropy x ∂μ) :
    R.information μ ≤ PathQubit.noisyInfo w L := by
  obtain ⟨_,_,t,_,hp,_,sp,_,f,l,e⟩ := R.reduce μ h
  exact e.ge.trans (PathQubit.entropy_ceiling (R.sample t) hp sp l a (b.trans f.ge))

theorem beats (lo : PathCode.length ≤ L) (h : R.budget L) :
    R.information μ + PathQubit.gain L < pathInfo (cos (usable L)) := by
  rw [PathQubit.gain,← add_assoc]
  exact lt_of_le_of_lt (add_le_add (add_le_add (R.qubit μ h) le_rfl) le_rfl)
    (persists (angular (le_min lo length_range.2.le) (min_le_right _ _)))

end
end PathMoments.Source
