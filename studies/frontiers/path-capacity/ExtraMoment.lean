import Frontiers.path_capacity.extensions.ConnectedSource

/-! A spare statistic: preserve any one additional continuous real
average. On an interval, d²+1 sample positions suffice for all three. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
  [OpensMeasurableSpace T] [PreconnectedSpace T] [LinearOrder T]
  (μ : Measure T) [IsProbabilityMeasure μ] {d : ℕ} [NeZero d] {L : ℝ}

theorem Source.more (R : Source T d) (h : R.budget L) {g : T → ℝ} (c : Continuous g) :
    ∃ n : ℕ, n+1 ≤ d^2+1 ∧ ∃ (t : Fin (n+1) → T) (p : Fin (n+1) → ℝ)
      (hp : ∀ i, 0 < p i), StrictMono t ∧ (∑ i, p i = 1) ∧
      (R.sample t).mix p = R.average μ ∧
      (∑ i, p i * R.entropy (t i)) = (∫ x, R.entropy x ∂μ) ∧
      PathCode.cost (R.sample t) ≤ L ∧ (R.sample t).chi hp = R.information μ ∧
      Match μ t p g := by
  let f := fun (x : T) (i : Option (Fin d × Fin d)) => i.elim (g x) (R.coordinates x)
  have a : Continuous f := by
    apply continuous_pi
    rintro (_|i)
    · exact c
    exact (continuous_apply i).comp R.coordinates_cont
  have r : Module.finrank ℝ (Option (Fin d × Fin d) → ℝ) = d^2+1 := by
    rw [Module.finrank_pi,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,← sq]
  obtain ⟨n,b,t,p,ht,hp,sp,w⟩ := connected_quadrature μ (by rw [r];omega) a
  have v : R.recorded μ t p := fun i => Match.coord (some i) (sum_exists μ a) w
  have e := R.read_state μ v sp
  have q := (R.read_entropy v sp).exact_sum
  exact ⟨n,b.trans_eq r,t,p,hp,ht,sp,e,q,h n t ht,R.preserve μ e q hp,
    Match.coord none (sum_exists μ a) w⟩

theorem Source.mean_noise (R : Source T 2) (h : R.budget L) {w : ℝ}
    (b : 0 ≤ w) (m : w ≤ ∫ x, height (R.state x) ∂μ) :
    R.information μ ≤ noisyInfo w L := by
  have c : Continuous fun x => height (R.state x) := by
    unfold height
    have u := R.regular
    fun_prop
  obtain ⟨_,_,t,p,hp,_,sp,_,_,l,e,k⟩ := R.more μ h c
  exact e.ge.trans (noise_ceiling (R.sample t) hp sp l b (m.trans k.exact_sum.ge))

end
end PathMoments
