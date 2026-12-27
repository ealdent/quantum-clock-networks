import Frontiers.path_capacity.extensions.QubitEndpoints

/-! Full finite equality classification on a positive path budget of at
most a right angle. No rank or non-repetition assumptions. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

variable {L : ℝ} {n : ℕ} (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}
variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (l : cost R ≤ L)
  (lo : 0 < L) (hi : L ≤ π/2)

include hp sp l hi in
theorem boundary (e : C R p L = cos L) : endpoints R L := by
  intro i
  by_contra! h
  obtain ⟨a,b⟩ := in_range R l i
  have k := interior hi ⟨a.lt_of_ne h.1.symm,b.lt_of_ne h.2⟩
  have t : (∑ j, p j * cos L) < C R p L := sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (project hi (in_range R l j)) (hp j).le)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left k (hp i)⟩
  rw [← Finset.sum_mul,sp,one_mul,e] at t
  exact lt_irrefl _ t

include hp sp l lo hi

theorem balance : 2 * meanFidelity R p - 1 = cos L ^ 2 ↔
    endpoints R L ∧ leftMass R p = 1/2 := by
  constructor
  · intro e
    have k := chord R hp sp l hi
    rw [e] at k
    have u := projected R hp sp l hi
    have g := cos_floor lo.le hi
    have v := boundary R hp sp l hi (le_antisymm
      (le_of_sq_le_sq (by linarith [sq_nonneg (S R p L)]) g) u)
    rw [cos_sum R sp v,sin_sum R sp v] at k
    have z : ((1-2*leftMass R p)*sin L)^2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have q := (mul_eq_zero.mp (sq_eq_zero_iff.mp z)).resolve_right
      (Real.sin_pos_of_pos_of_lt_pi lo (by linarith)).ne'
    exact ⟨v,by linarith⟩
  · rintro ⟨v,m⟩
    rw [← exactly R sp v l,cos_sum R sp v,sin_sum R sp v,m]
    ring

theorem classify : R.chi hp = pairInfo (cos L) ↔
    (∀ i, (R.state i).det = 0) ∧ endpoints R L ∧ leftMass R p = 1/2 := by
  have e := ceiling_iff R hp sp l lo
  rw [usable,min_eq_left hi,balance R hp sp l lo hi] at e
  exact e

theorem whole (h : R.chi hp = pairInfo (cos L)) :
    cost R = L ∧ angle R 0 (Fin.last n) = L ∧
    (∀ i, R.state i = R.state 0 ∨ R.state i = R.state (Fin.last n)) := by
  obtain ⟨_,v,m⟩ := (classify R hp sp l lo hi).mp h
  have t : cost R = L := by
    by_contra e
    have z (i : Fin (n+1)) := (v i).resolve_right (show place R i ≠ L from
      ((arrived R i).2.trans_lt (l.lt_of_ne e)).ne)
    simp only [leftMass,z,if_true,sp] at m
    norm_num at m
  refine ⟨t,(initial R v l _).trans ((last R).trans t),fun i => ?_⟩
  exact (v i).imp
    (fun a => same_place R _ _ (a.trans (first R).symm))
    (fun a => same_place R _ _ (a.trans ((last R).trans t).symm))

end
end PathQubit
