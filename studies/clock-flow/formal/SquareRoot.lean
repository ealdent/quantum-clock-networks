import ClockFlow.Profile

/-! Four stages at t=2. In spectral coordinates perturb the three
excited probabilities from (3,3,1)/7 to (3+u,3-2u,1+u)/7. -/
noncomputable section
namespace ClockFlow.Distance.Example
variable {u : ℝ}

def cost (u : ℝ) := 1 + 63/(3+u) + 63/(3-2*u) + 7/(1+u)
def miss (u : ℝ) := 1/50 - (cost u)⁻¹
def bias (u : ℝ) := 7/8 - (1/2 + 18/(48+7*u))

theorem scale (p : 0 < u) (q : u ≤ 1/2) :
    0 < miss u ∧ miss u ≤ u^2/50 ∧ u/20 ≤ bias u := by
  have d : 2 ≤ 3-2*u := by linarith
  have z : 0 < 3-2*u := by linarith
  have k : cost u = 50+7*u^2*(1/(3+u)+4/(3-2*u)+1/(1+u)) := by
    unfold cost
    generalize he : 3-2*u = w at z ⊢
    field_simp
    rw [← he]
    ring
  have lo : 50 < cost u := by rw [k]; exact lt_add_of_pos_right _ (by positivity)
  have hi : cost u ≤ 50+50*u^2 := by
    have i : 1/(3+u) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have j : 4/(3-2*u) ≤ 2 := by rw [div_le_iff₀ z]; linarith
    have l : 1/(1+u) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [k]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/(3+u)+4/(3-2*u)+1/(1+u) ≤ 4 by linarith)
      (sq_nonneg u)]
  have pos : 0 < cost u := by linarith
  unfold miss bias
  constructor
  · field_simp
    linarith
  constructor
  · field_simp
    nlinarith [mul_lt_mul_of_pos_right lo (sq_pos_of_pos p)]
  field_simp
  nlinarith

theorem no_linear (c : ℝ) (h : 0 < c) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧ 0 < miss u ∧ c*miss u < bias u := by
  let u := min (1/2:ℝ) (1/c)
  have p : 0 < u := lt_min (by norm_num) (by positivity)
  have q : u ≤ 1/2 := min_le_left _ _
  have r : u*c ≤ 1 := (le_div_iff₀ h).mp (min_le_right _ _)
  obtain ⟨e,f,g⟩ := scale p q
  refine ⟨u,p,q,e,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left f h.le,mul_le_mul_of_nonneg_left r p.le]

end ClockFlow.Distance.Example
