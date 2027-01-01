import ClockFlow.PhaseRate

/-! Finer ground clocks cannot give a linear response at two fixed
positive, dimensionless energies, even with singularly varying offsets. -/
noncomputable section
namespace ClockFlow.Scale
open Real Finset
variable {x y η δ M : ℝ} {P : Type*} [Fintype P] {T p : P → ℝ}

theorem exceptional (g : ∑ i, turn (T i) < π) {f : ℝ} (hf : 0 ≤ f) :
    (∑ i, if T i < 0 then f else 0) ≤ f := by
  classical
  by_cases h : ∃ j, T j < 0
  · obtain ⟨j,r⟩ := h
    rw [sum_eq_single j,if_pos r]
    · intro i _ ne
      exact if_neg (by linarith [apart g ne])
    simp
  push Not at h
  rw [sum_eq_zero (fun i _ => if_neg (not_lt.mpr (h i)))]
  exact hf

theorem aggregate (g : ∑ i, turn (T i) < π)
    (pos : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (bound : ∀ i, p i ≤ δ) (hd : 0 ≤ δ)
    (px : 0 < x) (hη : 0 < η) (guard : ∀ i, η ≤ 1 + p i*x*T i) (a : ℝ) :
    phase T p x ≤ a^2*π + (1-a)^2*x + δ*x^2 + δ*x/η := by
  have point (i : P) :
      turn (T i + 1/(p i*x)) ≤ a^2*turn (T i)+(1-a)^2*(p i*x)+δ*x^2*p i+
        (if T i < 0 then δ*x/η else 0) := by
    have z := mul_pos (pos i) px
    by_cases ne : T i < 0
    · rw [if_pos ne]
      have e := (simple_term z (guard i) hη).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound i) px.le) hη.le)
      exact e.trans (le_add_of_nonneg_left (by
        have := turn_pos (T i)
        have := pos i
        positivity))
    rw [if_neg ne,add_zero]
    have r := mul_le_mul_of_nonneg_right (bound i) (mul_nonneg (sq_nonneg x) (pos i).le)
    exact (ordinary z (not_lt.mp ne) a).trans (add_le_add le_rfl (by linarith))
  refine (sum_le_sum (s := univ) (fun i _ => point i)).trans ?_
  simp only [sum_add_distrib,← mul_sum,← sum_mul,norm,mul_one,one_mul]
  have z := exceptional g (show 0 ≤ δ*x/η by positivity)
  linarith [mul_le_mul_of_nonneg_left g.le (sq_nonneg a)]

theorem envelope (g : ∑ i, turn (T i) < π) (pos : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (bound : ∀ i, p i ≤ δ) (hd : 0 ≤ δ) (px : 0 < x)
    (hη : 0 < η) (guard : ∀ i, η ≤ 1 + p i*x*T i) :
    phase T p x ≤ π*x/(π+x) + δ*x^2 + δ*x/η := by
  have h := aggregate g pos norm bound hd px hη guard (x/(π+x))
  rwa [show (x/(π+x))^2*π + (1-x/(π+x))^2*x = π*x/(π+x) by
    have := pi_pos
    field_simp
    ring] at h

theorem second_read (pos : ∀ i, 0 < p i) (bound : ∀ i, p i ≤ δ)
    (px : 0 < x) (py : 0 < y) (hm : 0 ≤ M) (h : phase T p y ≤ turn (-M)) (i : P) :
    1 - x/y - M*δ*x ≤ 1 + p i*x*T i := by
  classical
  have v := (single_le_sum (f := fun j => turn (T j+1/(p j*y)))
    (fun j _ => (turn_pos _).le) (mem_univ i)).trans h
  have w := mul_le_mul_of_nonneg_left (turn_anti.le_iff_ge.mp v) (mul_pos (pos i) px).le
  have e : p i*x*(1/(p i*y)) = x/y := by have := pos i; field_simp
  rw [mul_add,e] at w
  linarith [mul_le_mul_of_nonneg_right (bound i) (mul_nonneg hm px.le)]

theorem two_energies (g : ∑ i, turn (T i) < π)
    (pos : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (bound : ∀ i, p i ≤ δ) (hd : 0 ≤ δ) (small : δ ≤ 1/6) :
    3*π/4 < phase T p 2 ∨ 1/(π+1)-4*δ ≤ 1 - phase T p 1 := by
  by_cases h : 3*π/4 < phase T p 2
  · exact Or.inl h
  right
  have b : phase T p 2 ≤ turn (-1) := by
    rw [turn,arctan_neg,arctan_one]
    linarith
  have a := envelope g pos norm bound hd (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<1/3) (fun i => le_trans (by linarith)
      (second_read pos bound (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)
        zero_le_one b i))
  have e : π/(π+1) + 1/(π+1) = 1 := by
    have := pi_pos
    field_simp
  norm_num at a
  linarith

end ClockFlow.Scale
