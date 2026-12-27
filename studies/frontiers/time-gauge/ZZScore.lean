import Frontiers.time_gauge.extensions.RobustOrder
import Frontiers.time_gauge.order.Arrow

/-! A fully calibrated two-qubit test. The Hamiltonian is c Z ⊗ Z.
The error radius refers to the unnormalized sum of squared minors. -/
namespace ReadingOrder
open Arrow Emerge Matrix NormedSpace
open scoped Kronecker Matrix.Norms.Operator
noncomputable section

def phases (a b : ℂ) : Op := diagonal (fun x => if x.1 = x.2 then a else b)

theorem turn_zz (c t : ℝ) :
    turn (coupling 0 0 c) t =
      phases (Complex.exp (-(t*c : ℝ) * Complex.I)) (Complex.exp ((t*c : ℝ) * Complex.I)) := by
  let f : Two → ℂ := fun x => if x.1 = x.2 then -((t*c : ℝ) : ℂ) * Complex.I
    else ((t*c : ℝ) : ℂ) * Complex.I
  have d : t • ((-Complex.I) • coupling 0 0 c) = diagonalRingHom Two ℂ f := by
    ext ⟨i,j⟩ ⟨k,l⟩
    show _ = diagonal f _ _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [coupling, pz, kroneckerMap_apply, Matrix.diagonal, f, Complex.real_smul] <;> ring
  have dc : Continuous (diagonalRingHom Two ℂ) :=
    LinearMap.continuous_of_finiteDimensional (diagonalLinearMap Two ℝ ℂ)
  rw [turn, d, ← map_exp ℝ (diagonalRingHom Two ℂ) dc f]
  show diagonal _ = diagonal _
  congr 1
  funext x
  rw [Pi.coe_exp, exp_eq_exp ℝ ℂ, ← Complex.exp_eq_exp_ℂ]
  unfold f
  split <;> rfl

set_option maxHeartbeats 1000000 in
theorem phases_score (a b : ℂ) :
    content (phases a b) = 4 * Complex.normSq (a*a - b*b) := by
  have flip : Complex.normSq (b*b - a*a) = Complex.normSq (a*a - b*b) := by
    rw [← neg_sub, Complex.normSq_neg]
  simp [content, joint, minor, realign, phases, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.diagonal, flip]
  ring_nf
  simp

theorem sine_sq (u : ℝ) :
    Complex.normSq (Complex.exp (-(u:ℂ) * Complex.I) * Complex.exp (-(u:ℂ) * Complex.I)
      - Complex.exp ((u:ℂ) * Complex.I) * Complex.exp ((u:ℂ) * Complex.I)) =
      4 * Real.sin (2 * u) ^ 2 := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  have h : Complex.exp (-(u:ℂ) * Complex.I + -(u:ℂ) * Complex.I)
      - Complex.exp ((u:ℂ) * Complex.I + (u:ℂ) * Complex.I)
       = (-2 * Complex.I) * (Real.sin (2*u) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    rw [show -(u:ℂ) * Complex.I + -(u:ℂ) * Complex.I = -(2*u : ℂ) * Complex.I by ring,
      show (u:ℂ) * Complex.I + (u:ℂ) * Complex.I = (2*u : ℂ) * Complex.I by ring]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [h, map_mul, Complex.normSq_ofReal]
  norm_num [Complex.normSq_ofReal, pow_two]

theorem profile_zz (c t : ℝ) :
    profile (coupling 0 0 c) t = 16 * Real.sin (2 * (t*c)) ^ 2 := by
  rw [profile, turn_zz, phases_score, sine_sq]
  ring

def contrast (c τ : ℝ) :=
  profile (coupling 0 0 c) (2*τ) - profile (coupling 0 0 c) τ

/-- Completing the square determines the optimal sampling interval. -/
theorem contrast_eq (c τ : ℝ) :
    contrast c τ = 9 - (8 * Real.sin (2 * (τ*c)) ^ 2 - 3) ^ 2 := by
  rw [contrast, profile_zz, profile_zz,
    show 2 * (2 * τ * c) = 2 * (2 * (τ*c)) by ring, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq (2 * (τ*c))
  linear_combination 64 * Real.sin (2 * (τ*c)) ^ 2 * h

theorem contrast_le (c τ : ℝ) : contrast c τ ≤ 9 := by
  rw [contrast_eq]
  exact sub_le_self _ (sq_nonneg _)

theorem contrast_best_iff (c τ : ℝ) :
    contrast c τ = 9 ↔ Real.sin (2 * (τ*c)) ^ 2 = 3 / 8 := by
  rw [contrast_eq]
  constructor
  · intro e
    have h : (8 * Real.sin (2 * (τ*c)) ^ 2 - 3) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp h]
  · intro e
    rw [e]
    norm_num

/-- Attainment inside the interval where the scalar profile is increasing. -/
theorem best_spacing {c : ℝ} (hc : 0 < c) :
    ∃ τ > 0, 4 * (τ * c) ≤ Real.pi / 2 ∧ contrast c τ = 9 := by
  have cont : Continuous (fun x : ℝ => Real.sin x ^ 2) := Real.continuous_sin.pow 2
  have pos := Real.pi_pos
  have v : Real.sin (Real.pi / 4) ^ 2 = 1/2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  obtain ⟨u,hu,us⟩ := intermediate_value_Icc (show 0 ≤ Real.pi / 4 by positivity)
    cont.continuousOn (show (3/8 : ℝ) ∈ Set.Icc (Real.sin 0 ^ 2) (Real.sin (Real.pi / 4) ^ 2)
      by rw [v]; constructor <;> norm_num)
  change Real.sin u ^ 2 = 3/8 at us
  have u₀ : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; norm_num at us)
  have eq : 2 * (u / (2*c) * c) = u := by field_simp
  refine ⟨u / (2*c), by positivity, by linarith [hu.2], (contrast_best_iff _ _).mpr ?_⟩
  rwa [eq]

def ReadsZZ (c τ ε : ℝ) : Prop :=
  Decodable ε (profile (coupling 0 0 c) 0) (profile (coupling 0 0 c) τ)
    (profile (coupling 0 0 c) (2 * τ))

theorem score_grows {c τ : ℝ} (hc : 0 < c) (ht : 0 < τ) (short : 4 * (τ * c) ≤ Real.pi / 2) :
    profile (coupling 0 0 c) τ < profile (coupling 0 0 c) (2 * τ) := by
  rw [profile_zz, profile_zz]
  have z := mul_pos ht hc
  have sm := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ 2 * (τ*c) by linarith [Real.pi_pos])
    (show 2 * (2*τ*c) ≤ Real.pi / 2 by linarith)
    (by linarith)
  have nn := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 2*(τ*c) by linarith) (by linarith)
  exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) sm) (by norm_num)

/-- An unknown permutation of three equally spaced readings can be
decoded somewhere on the first monotone branch exactly below error 9/2.
Only the scalar scores are available, with arbitrary bounded errors. -/
theorem zz_tolerance {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    (∃ τ > 0, 4 * (τ * c) ≤ Real.pi / 2 ∧ ReadsZZ c τ ε) ↔ ε < 9/2 := by
  constructor
  · rintro ⟨τ,p,b,d⟩
    have h := (sharp hε (score_grows hc p b).le).mp d
    have hi := contrast_le c τ
    unfold contrast at hi
    linarith
  · intro low
    obtain ⟨τ,p,b,h⟩ := best_spacing hc
    unfold contrast at h
    exact ⟨τ,p,b,(sharp hε (score_grows hc p b).le).mpr (by linarith)⟩

end
end ReadingOrder
