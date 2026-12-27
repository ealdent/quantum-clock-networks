import Frontiers.path_capacity.extensions.QubitChord

/-! For every budget the best two pure endpoints already achieve
the optimum over every finite list of mixed qubits. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

variable {L : ℝ}

theorem capped (lo : 0 ≤ L) : usable L ∈ Set.Icc (0:ℝ) (π/2) :=
  ⟨le_min lo (by linarith [pi_pos]),min_le_right _ _⟩

theorem cos_floor (lo : 0 ≤ L) (hi : L ≤ π/2) : 0 ≤ cos L :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hi⟩

theorem square_range (L : ℝ) : 1-cos L ^ 2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [Real.sin_sq_add_cos_sq L,sq_nonneg (sin L)],by linarith [sq_nonneg (cos L)]⟩

theorem endpoint (lo : 0 ≤ L) (hi : L ≤ π/2) :
    ent (1-cos L ^ 2) = pairInfo (cos L) := by
  rw [ent,rad,sub_sub_cancel,Real.sqrt_sq (cos_floor lo hi),pairInfo]

variable {n : ℕ} (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}

theorem nonneg (l : cost R ≤ L) : 0 ≤ L := by
  rw [← first R]
  exact (in_range R l 0).2

variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (l : cost R ≤ L)
include hp sp l

theorem floor : cos (usable L) ^ 2 ≤ 2 * meanFidelity R p - 1 := by
  unfold usable
  rcases le_total L (π/2) with u|u
  · rw [min_eq_left u]
    exact projection_bound R hp sp l u
  · rw [min_eq_right u,cos_pi_div_two]
    linarith [(mean_range R hp sp).1]

theorem ceiling : R.chi hp ≤ pairInfo (cos (usable L)) := by
  obtain ⟨a,b⟩ := capped (nonneg R l)
  rw [← endpoint a b]
  exact (entropy_bound R hp sp).trans
    (ent_strict.monotoneOn (domain R hp sp) (square_range _) (by linarith [floor R hp sp l]))

theorem ceiling_iff (lo : 0 < L) : R.chi hp = pairInfo (cos (usable L)) ↔
    (∀ i, (R.state i).det = 0) ∧ 2 * meanFidelity R p - 1 = cos (usable L) ^ 2 := by
  obtain ⟨a,b⟩ := capped lo.le
  rw [← endpoint a b]
  have h : 0 < usable L := lt_min lo (by linarith [pi_pos])
  have g : cos (usable L) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h
  constructor
  · intro e
    have q := floor R hp sp l
    have s : 2 * meanFidelity R p - 1 = cos (usable L) ^ 2 := by
      by_contra! v
      have t := ent_strict (domain R hp sp) (square_range (usable L))
        (by linarith [lt_of_le_of_ne q (Ne.symm v)])
      exact (lt_of_le_of_lt (entropy_bound R hp sp) t).ne e
    have m : meanFidelity R p < 1 := by nlinarith [cos_floor a b]
    rw [show 1-cos (usable L)^2 = 2*(1-meanFidelity R p) by linarith] at e
    exact ⟨(equality R hp sp m).mp e,s⟩
  · rintro ⟨v,z⟩
    rw [pure_equal R hp sp v,show 2*(1-meanFidelity R p)=1-cos (usable L)^2 by linarith]

omit hp sp l in
theorem optimum (lo : 0 ≤ L) :
    ∃ x : SignalLab.Vectors 2 2, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      cost (pureSignals u) ≤ L ∧ (pureSignals u).chi fair_pos = pairInfo (cos (usable L)) ∧
      ∀ (m : ℕ) (T : Ensemble (m+1) (Fin 2)) (w : Fin (m+1) → ℝ) (h : ∀ i, 0 < w i),
        (∑ i, w i) = 1 → cost T ≤ L → T.chi h ≤ (pureSignals u).chi fair_pos := by
  obtain ⟨a,b⟩ := capped lo
  obtain ⟨x,u,v,e,s⟩ := binary_attained a b
  refine ⟨x,u,v,e.trans_le (min_le_left _ _),s,?_⟩
  exact fun _ T _ h q r => (ceiling T h q r).trans s.ge

end
end PathQubit
