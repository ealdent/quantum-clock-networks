import ClockFlow.StaticSamples

/-! The Cayley filter sees the entire continuous half-orbit, even
if its powers have large norms on the original operator algebra.
Normalize the damping rate to two by rescaling the real parameter. -/
noncomputable section
namespace ClockFlow.Laplace
open Real Filter Topology Support
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {φ : E →L[ℝ] ℝ}

/-- R n is the resolvent at n+2. -/
structure Bank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  R : ℕ → E →L[ℝ] E
  small : ∀ n x, ‖R n x‖ ≤ (1/2:ℝ)*‖x‖
  step : ∀ n x, R (n+1) x = R n x - R (n+1) (R n x)
  commute : ∀ n x, R n (R 0 x) = R 0 (R n x)

namespace Bank
variable (L : Bank E)

def U : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (4:ℝ) • L.R 0

theorem stepU (x : E) : L.U x = x - (4:ℝ) • L.R 0 x := rfl

theorem power (n k : ℕ) (x : E) : L.U^[k] (L.R n x) = L.R n (L.U^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,L.stepU,L.stepU,
      map_sub,map_smul,L.commute]

def Blind (φ : E →L[ℝ] ℝ) (x : E) := ∀ k : ℕ, φ (L.U^[k] x) = 0

theorem shift (h : L.Blind φ x) (k : ℕ) : L.Blind φ (L.U^[k] x) := by
  intro j
  rw [← Function.iterate_add_apply]
  exact h _

theorem first (h : L.Blind φ x) : L.Blind φ (L.R 0 x) := by
  intro k
  rw [L.power]
  have g := h (k+1)
  rw [Function.iterate_succ_apply',L.stepU,map_sub,map_smul,h,smul_eq_mul] at g
  linarith

theorem decay (n : ℕ) (prev : ∀ y, L.Blind φ y → L.Blind φ (L.R n y)) (m : ℕ) :
    ∀ y, L.Blind φ y → ‖φ (L.R (n+1) y)‖ ≤ ‖φ‖*(1/2:ℝ)^m*‖y‖ := by
  induction m with
  | zero =>
    intro y _
    rw [pow_zero,mul_one]
    apply (φ.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith [L.small (n+1) y,norm_nonneg y]
  | succ m ih =>
    intro y hy
    have k : φ (L.R n y) = 0 := prev _ hy 0
    rw [L.step,map_sub,k,zero_sub,norm_neg,pow_succ]
    apply (ih _ (prev _ hy)).trans
    convert mul_le_mul_of_nonneg_left (L.small n y)
      (show 0 ≤ ‖φ‖*(1/2:ℝ)^m by positivity) using 1
    ring

theorem all (h : L.Blind φ x) (n : ℕ) : L.Blind φ (L.R n x) := by
  induction n generalizing x with
  | zero => exact L.first h
  | succ n ih =>
    intro k
    rw [L.power]
    have d := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul ‖φ‖).mul_const ‖L.U^[k] x‖
    rw [mul_zero,zero_mul] at d
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto d (Eventually.of_forall fun m => L.decay n (fun y t => ih t) m _
      (L.shift h k))

end Bank
end ClockFlow.Laplace
