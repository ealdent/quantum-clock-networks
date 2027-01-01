import ClockFlow.Threshold

/-! Turn a bound on entrywise calibration error into a bound on the
observed score. Only the real part of a solution is needed. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
open scoped ComplexConjugate
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ}
    {E : Matrix P P ℂ} {x : P → ℂ} {τ δ η : ℝ}

def mass (r : P → ℝ) (x : P → ℂ) := ∑ i, r i*sq (x i)

theorem cost_floor (s : Census.Signs S) (h : Safe fun i => τ*r i)
    (t : 1 < τ) (x : P → ℂ) :
    (τ-1)*mass r x ≤ τ * cost r S x := by
  have p : 0 < τ := by linarith
  have e := cost_nonneg h s x
  have a : (∑ i, τ*r i*sq (x i)) = τ * mass r x := by
    rw [mass,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have b : pair (fun i => τ*r i) S x x = τ^2 * pair r S x x := by
    simp only [pair,mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  rw [cost,a,b] at e
  apply le_of_mul_le_mul_left _ p
  change _ ≤ τ*(τ*(mass r x - pair r S x x))
  linear_combination e

def Disturbed (r : P → ℝ) (S : Matrix P P ℝ) (E : Matrix P P ℂ) (x : P → ℂ) :=
  ∀ i, x i + I*(∑ j, ((r j * S i j : ℝ) : ℂ) * x j) +
    (∑ j, (r j : ℂ)*E i j*x j) = 1

theorem observed_error (v : Disturbed r S E x) :
    reading r x - cost r S x = ∑ i, ∑ j, r i*r j*(conj (x i)*E i j*x j).re := by
  rw [reading,cost,pair,sub_sub_eq_add_sub,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have q := congrArg (fun z => ((r i:ℂ) * conj (x i) * z).re) (v i)
  simp only [mul_add,← mul_assoc,mul_sum] at q
  have e : ∀ j, ((r i:ℂ) * conj (x i) * I * ((r j * S i j : ℝ) : ℂ) * x j).re =
      -(r i*r j*(S i j*wedge (x i) (x j))) := by
    intro j
    simp [wedge]
    ring
  have f : ∀ j, ((r i : ℂ) * conj (x i) * (r j : ℂ)*E i j*x j).re =
      r i*r j*(conj (x i)*E i j*x j).re := by
    intro j
    simp
    ring
  have d : ((r i:ℂ) * conj (x i) * x i).re = r i * sq (x i) := by
    simp [sq]; ring
  simp only [add_re,re_sum,mul_one,d,e,f, sum_neg_distrib] at q
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re] at q
  linarith

omit [Fintype P] in
theorem error_entry {z : ℂ} (he : ‖z‖ ≤ η) (x y : ℂ) :
    -(conj x*z*y).re ≤ η/2 * (sq x + sq y) := by
  have p : ∀ z : ℂ, sq z = ‖z‖^2 := by intro w; rw [Complex.sq_norm]; simp [sq,normSq_apply,pow_two]
  rw [p x,p y]
  have e : -(conj x*z*y).re ≤ ‖conj x*z*y‖ := (neg_le_abs _).trans (abs_re_le_norm _)
  rw [norm_mul,norm_mul,norm_conj] at e
  have h₁ := mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  have h₂ := mul_nonneg ((norm_nonneg _).trans he) (sq_nonneg (‖x‖-‖y‖))
  linarith

theorem error_mass (h : Safe r) (v : Disturbed r S E x) (he : ∀ i j, ‖E i j‖ ≤ η) :
    cost r S x - reading r x ≤ (η * ∑ i, r i) * mass r x := by
  rw [← neg_sub,observed_error v,← sum_neg_distrib]
  have q : ∑ i, ∑ j, r i*r j*(η/2*(sq (x i)+sq (x j))) =
      (η * ∑ i, r i) * mass r x := by
    have p : ∑ i, ∑ j, r i*r j*sq (x i) = mass r x * ∑ j, r j := by
      rw [mass,sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have w : ∑ i, ∑ j, r i*r j*sq (x j) = mass r x * ∑ j, r j := by
      rw [sum_comm,← p]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp_rw [show ∀ i j, r i*r j*(η/2*(sq (x i)+sq (x j))) =
      η/2*(r i*r j*sq (x i)+r i*r j*sq (x j)) from fun i j => by ring]
    simp only [← mul_sum]
    simp only [sum_add_distrib,p,w]
    ring
  rw [← q]
  apply sum_le_sum
  intro i _
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (error_entry (he i j) _ _)
    (mul_nonneg (h.positive i).le (h.positive j).le)

end ClockFlow.Envelope
