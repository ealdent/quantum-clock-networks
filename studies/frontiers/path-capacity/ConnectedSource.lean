import Frontiers.path_capacity.extensions.ConnectedHull
import Frontiers.path_capacity.extensions.PathEquivalence

/-! Exact sampling on connected parameter spaces requires at most
d² positions. No differentiability and no density assumption. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
  [OpensMeasurableSpace T] [PreconnectedSpace T] [LinearOrder T]
  (μ : Measure T) [IsProbabilityMeasure μ] {d : ℕ} [NeZero d] {L z : ℝ}

theorem Source.connected (R : Source T d) (h : R.budget L) :
    ∃ n : ℕ, n+1 ≤ d^2 ∧ ∃ (t : Fin (n+1) → T) (p : Fin (n+1) → ℝ)
      (hp : ∀ i, 0 < p i), StrictMono t ∧ (∑ i, p i = 1) ∧
      (R.sample t).mix p = R.average μ ∧
      (∑ i, p i * R.entropy (t i)) = (∫ x, R.entropy x ∂μ) ∧
      PathCode.cost (R.sample t) ≤ L ∧ (R.sample t).chi hp = R.information μ := by
  have f : Module.finrank ℝ (Fin d × Fin d → ℝ) = d^2 := by
    rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,← sq]
  obtain ⟨n,b,t,p,ht,hp,sp,r⟩ := connected_quadrature μ (by rw [f]; exact pow_pos (NeZero.pos d) _)
    R.coordinates_cont
  have v : R.recorded μ t p := fun i => Match.coord i (sum_exists μ R.coordinates_cont) r
  have e := R.read_state μ v sp
  have q := (R.read_entropy v sp).exact_sum
  exact ⟨n,b.trans_eq f,t,p,hp,ht,sp,e,q,h n t ht,R.preserve μ e q hp⟩

theorem connected_values : attainable d L z ↔ listed d (d^2) L z := by
  refine ⟨?_,list_suffices⟩
  rintro ⟨R,ν,b,h,rfl⟩
  obtain ⟨m,k,t,p,hp,_,sp,_,_,l,e⟩ := R.connected ν h
  exact ⟨m,k,R.sample t,p,hp,sp,l,e⟩

theorem Source.connected_change (R : Source T d) (h : R.budget L) :
    ∃ n : ℕ, n+1 ≤ d^2 ∧ ∃ (x : SignalLab.Vectors (n+1) (n+1))
      (u : SignalLab.Units x) (p : Fin (n+1) → ℝ) (hp : ∀ i, 0 < p i),
      (∀ i a, (x i a).im = 0) ∧ (∑ i, p i = 1) ∧ PathCode.cost (pureSignals u) ≤ L ∧
      R.information μ ≤ (pureSignals u).chi hp ∧
      attainable (n+1) L ((pureSignals u).chi hp) := by
  obtain ⟨n,b,t,p,hp,_,sp,_,_,l,e⟩ := R.connected μ h
  obtain ⟨x,u,r,s,j⟩ := shorter (R.sample t) hp sp
  exact ⟨n,b,x,u,p,hp,r,sp,s.trans l,e.ge.trans j,from_list _ hp sp (s.trans l)⟩

end
end PathMoments
