import Frontiers.path_capacity.extensions.QubitJoint

/-! A qubit list can be replaced by an equiprobable pair without
increasing cost or decreasing information, preserving two exact averages.
The pair is free to use two new states. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

variable {L w : ℝ} {n : ℕ} (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}

theorem fits {r : ℝ} (a : 0 ≤ L) (b : cos (usable L) ≤ r) : arccos r ≤ L := by
  obtain ⟨u,v⟩ := capped a
  have h := Real.antitone_arccos b
  rw [Real.arccos_cos u (by linarith)] at h
  exact h.trans (min_le_left _ _)

theorem compress (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    ∃ T : Ensemble 2 (Fin 2), (∀ i, height (T.state i) = averageHeight R p) ∧
      averageHeight T fair = averageHeight R p ∧ meanFidelity T fair = meanFidelity R p ∧
      cost T ≤ cost R ∧ R.chi hp ≤ T.chi fair_pos := by
  have z := height_range (R.mix_pos hp) (trace_mix R sp)
  have hw : 0 ≤ averageHeight R p := each R hp sp fun i => (height_range (R.ps i) (R.tr i)).1
  have e := spread R hp sp
  have b : averageHeight R p ^ 2 ≤ 2 * meanFidelity R p - 1 := by nlinarith [z.1,z.2]
  have c := (mean_range R hp sp).2
  obtain ⟨T,u,m,f,l,v⟩ := make_pair hw (le_sqrt_of_sq_le b) (sqrt_le_one.mpr (by linarith))
  have d := Real.sq_sqrt ((sq_nonneg _).trans b)
  rw [d] at f v
  refine ⟨T,u,m,by linarith,?_,?_⟩
  · rw [l]
    exact fits (nonneg R le_rfl) (le_sqrt_of_sq_le (floor R hp sp le_rfl))
  · rw [v,show 1 - (2 * meanFidelity R p - 1) + averageHeight R p ^ 2 =
        height (R.mix p)^2 by linarith]
    exact difference R hp sp

theorem noise_optimum (a : 0 ≤ L) (b : w ∈ Set.Icc (0:ℝ) 1) :
    ∃ T : Ensemble 2 (Fin 2), (∀ i, height (T.state i) = w) ∧ averageHeight T fair = w ∧
      cost T = min (usable L) (arccos w) ∧ cost T ≤ L ∧
      T.chi fair_pos = noisyInfo w L ∧
      ∀ (m : ℕ) (A : Ensemble (m+1) (Fin 2)) (q : Fin (m+1) → ℝ) (h : ∀ i, 0 < q i),
        (∑ i, q i) = 1 → cost A ≤ L → w ≤ averageHeight A q → A.chi h ≤ T.chi fair_pos := by
  obtain ⟨u,v⟩ := capped a
  have k := cos_floor u v
  obtain ⟨T,e,m,_,l,j⟩ := make_pair b.1 (le_max_left w (cos (usable L)))
    (max_le b.2 (Real.cos_le_one _))
  have t := Real.arccos_cos u (show usable L ≤ π by linarith)
  have s : cost T = min (usable L) (arccos w) ∧ T.chi fair_pos = noisyInfo w L := by
    unfold noisyInfo
    rcases le_total w (cos (usable L)) with r|r
    · have g := Real.antitone_arccos r
      rw [t] at g
      rw [max_eq_right r,t] at l
      rw [max_eq_right r] at j
      rw [min_eq_left g,min_eq_right (by linarith [pow_le_pow_left₀ b.1 r 2] :
        1-cos (usable L)^2+w^2 ≤ 1)]
      exact ⟨l,j⟩
    · have g := Real.antitone_arccos r
      rw [t] at g
      rw [max_eq_left r] at l j
      rw [min_eq_right g,min_eq_left (by linarith [pow_le_pow_left₀ k r 2] :
        1 ≤ 1-cos (usable L)^2+w^2)]
      rw [sub_add_cancel] at j
      exact ⟨l,j⟩
  refine ⟨T,e,m,s.1,l.trans_le (fits a (le_max_right _ _)),s.2,?_⟩
  exact fun _ A _ h q r f => (noise_ceiling A h q r b.1 f).trans s.2.ge

end
end PathQubit
