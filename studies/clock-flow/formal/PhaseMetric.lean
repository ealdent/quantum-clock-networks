import ClockFlow.PhaseLab

/-! The overlap test is the distance between normalized projectors.
Near stationarity makes a whole cube of rephasings nearly invisible. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open scoped ComplexConjugate
open Finset
variable {I S : Type*} [Fintype I]

def rotate (x : Signs I) (P : Panel I) : Panel I := fun u v => P u v * factor x u v

def gapSq (P Q : Panel I) : ℝ := (∑ u, ∑ v, ‖P u v - Q u v‖^2) / 2

omit [Fintype I] in
theorem expand (x : Signs I) (P Q : Panel I) (u v : Cell I) :
    ‖rotate x P u v - Q u v‖^2 =
    ‖P u v‖^2 + ‖Q u v‖^2 - 2*piece P Q u v x := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    rotate,norm_mul,unit,mul_one,piece,mul_right_comm (P u v)]

variable [DecidableEq I] {P Q : Panel I}

theorem distance (hp : Spread P) (hq : Spread Q) (x : Signs I) :
    gapSq (rotate x P) Q = 1-score P Q x := by
  have p := hp.normalized
  have q := hq.normalized
  unfold row at p q
  simp only [gapSq,expand,sum_sub_distrib,sum_add_distrib,← mul_sum,score,p,q]
  ring

def off (ρ : I → I → ℂ) : ℝ :=
  ∑ i, ∑ j, if i=j then 0 else ‖ρ i j‖^2

def change (ρ : I → I → ℂ) (x : Signs I) :=
  ∑ i, ∑ j, ‖char x i j * ρ i j - ρ i j‖^2

theorem invisible (ρ : I → I → ℂ) (x : Signs I) : change ρ x ≤ 4*off ρ := by
  unfold off change
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with e
  · subst j
    simp [self]
  have h := norm_sub_le (char x i j * ρ i j) (ρ i j)
  have c : ‖char x i j‖ = 1 := by simp [char,z_norm]
  rw [norm_mul,c,one_mul] at h
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

def defect (ρ : I → I → ℂ) (E : I → ℝ) := ∑ i, ∑ j, (E i-E j)^2*‖ρ i j‖^2

theorem gap_control (ρ : I → I → ℂ) (E : I → ℝ) (g : ℝ)
    (basis : ∀ i j, i ≠ j → ρ i j = 0 ∨ g^2 ≤ (E i-E j)^2) :
    g^2 * off ρ ≤ defect ρ E := by
  unfold off defect
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with d
  · rw [mul_zero]; positivity
  rcases basis i j d with z|w
  · simp [z]
  exact mul_le_mul_of_nonneg_right w (sq_nonneg _)

theorem stability [Nonempty I] [Fintype S] {R : S → Panel I} {L : ℝ}
    (ρ : I → I → ℂ) (hp : Spread P) (hr : ∀ s, Spread (R s))
    (tight : 4*L^2*off ρ ≤ 1/4)
    (localBound : ∀ x, ∃ s, gapSq (rotate x P) (R s) ≤ L^2 * change ρ x) :
    Real.exp (Fintype.card I*(1/4-4*L^2*off ρ)^2/64) ≤ Fintype.card S := by
  apply exponential hp hr tight
  intro x
  obtain ⟨s,h⟩ := localBound x
  rw [distance hp (hr s)] at h
  exact ⟨s,by linarith only [h,mul_le_mul_of_nonneg_left (invisible ρ x) (sq_nonneg L)]⟩

end ClockFlow.PhaseOrbit
