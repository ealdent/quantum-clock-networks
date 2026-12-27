import Frontiers.path_capacity.extensions.Persists

/-! Realizations throughout the interval, including the right angle.
For larger budgets the very same right-angle design is feasible. -/
namespace PathCode
open Matrix Real SignalRead SignalInfo Finset
noncomputable section

def design (L : ℝ) := chain ends middle
  (Real.sqrt (ends * middle) * cos (L/2)) (ends * overlap)

variable {L : ℝ}

theorem angular (lo : length ≤ L) (hi : L ≤ π/2) : valid (cos L) := by
  obtain ⟨a,b⟩ := length_range
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith,hi⟩,
    Real.antitoneOn_cos ⟨a.le,by linarith⟩ ⟨by linarith,by linarith⟩ lo⟩

theorem weighted (h : valid (cos L)) :
    (design L).PosSemidef ∧ seriesEntropy (design L) = pathInfo (cos L) := by
  have r : ends+ends*overlap+middle = bot (cos L)+top (cos L) := by
    rw [even_sum,remTrace,oddVal]
    linear_combination sum_weights
  have k : cos L = 2 * cos (L/2)^2 - 1 := by
    rw [← cos_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have dt : (ends + ends * overlap) * middle -
      2 * (Real.sqrt (ends * middle) * cos (L/2))^2 = bot (cos L) * top (cos L) := by
    obtain ⟨a,b⟩ := positive_weights
    rw [even_product h,k,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have e : (design L).charpoly = ∏ i : Fin 3,
      (Polynomial.X - Polynomial.C (![oddVal,bot (cos L),top (cos L)] i)) := by
    rw [design,split _ _ _ _ _ _ r dt,oddVal,mul_sub,mul_one]
  have t : (design L).trace = 1 := by
    simp [trace,Fin.sum_univ_succ,design,chain]
    linarith [sum_weights]
  have n (i : Fin 3) : 0 ≤ ![oddVal,bot (cos L),top (cos L)] i := by
    fin_cases i <;> simp <;> linarith [odd_box.1,(bot_box h).1,(top_box h).1]
  obtain ⟨u,p⟩ := spectrum (reflected _ _ _ _) t e n
  exact ⟨u,by simpa [Fin.sum_univ_succ,pathInfo,add_assoc] using p⟩

theorem construct (lo : length ≤ L) (hi : L ≤ π/2) :
    ∃ x : SignalLab.Vectors 3 3, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      SignalLab.gram prior x = toComplex (design L) ∧
      cost (pureSignals u) = L ∧ (pureSignals u).chi prior_pos = pathInfo (cos L) := by
  have z := weighted (angular lo hi)
  have d (i : Fin 3) : design L i i = prior i := by fin_cases i <;> rfl
  obtain ⟨x,u,r,g,h⟩ := real_code prior_pos prior_one z.1 d
  refine ⟨x,u,r,g,?_,h.trans z.2⟩
  have a := length_range.1
  have n : 0 ≤ cos (L/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  have l : angle (pureSignals u) 0 1 = L/2 := by
    apply angle_eq (by linarith) (by linarith)
    exact exact_root u prior_pos g n rfl
  have t : angle (pureSignals u) 1 2 = L/2 := by
    apply angle_eq (by linarith) (by linarith)
    apply exact_root u prior_pos g n
    change Real.sqrt (ends*middle) * cos (L/2) = Real.sqrt (middle*ends) * cos (L/2)
    rw [mul_comm middle]
  rw [cost,Fin.sum_univ_two]
  change angle (pureSignals u) 0 1 + angle (pureSignals u) 1 2 = L
  rw [l,t,add_halves]

def usable (L : ℝ) := min L (π/2)

theorem pair_cap {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble 2 E) (l : cost R ≤ L) :
    R.chi hp ≤ pairInfo (cos (usable L)) := by
  have e : cost R ≤ π/2 := by
    rw [length_two,angle,Real.arccos_le_pi_div_two]
    exact root_ge _ _
  have a : 0 ≤ cost R := by rw [length_two,angle];exact arccos_nonneg _
  exact binary_ceiling (a.trans (le_min l e)) (min_le_right _ _) hp sp R (le_min l e)

theorem all_larger (lo : length ≤ L) :
    ∃ x : SignalLab.Vectors 3 3, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      cost (pureSignals u) ≤ L ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble 2 E)
        (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i), (∑ i, p i) = 1 → cost R ≤ L →
          R.chi hp + 3/10^13 + (far-cos (usable L))/8 < (pureSignals u).chi prior_pos := by
  have a : length ≤ usable L := le_min lo length_range.2.le
  have b : usable L ≤ π/2 := min_le_right _ _
  obtain ⟨x,u,r,_,l,h⟩ := construct a b
  refine ⟨x,u,r,l.trans_le (min_le_left _ _),?_⟩
  intro E _ _ _ R p hp sp v
  rw [h]
  exact lt_of_le_of_lt (add_le_add (add_le_add (pair_cap hp sp R v) le_rfl) le_rfl)
    (persists (angular a b))

end
end PathCode
