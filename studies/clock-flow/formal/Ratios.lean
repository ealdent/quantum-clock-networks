import ClockFlow.LogOdds

/-! A concrete choice of two independent controls, with ratios
2 to 1 and 3 to 1. No number-theoretic approximation is needed. -/
noncomputable section
namespace ClockFlow.Calibration
open Real

theorem two_three : Incommensurate (log 2) (log 3) := by
  rintro ⟨u,m,n,a,b⟩
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hq : 0 < log 3 := log_pos (by norm_num)
  have hn : n ≠ 0 := by
    intro e
    rw [e,zero_smul] at b
    exact hq.ne b
  rw [zsmul_eq_mul] at a b
  have l : (n:ℝ)*log 2 = (m:ℝ)*log 3 := by rw [← a,← b]; ring
  have g := congrArg abs l
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq] at g
  have k : log ((2:ℝ)^n.natAbs) = log ((3:ℝ)^m.natAbs) := by
    rw [log_pow,log_pow]
    simpa using g
  have c := log_injOn_pos (show (2:ℝ)^n.natAbs ∈ Set.Ioi 0 from by
    rw [Set.mem_Ioi]; positivity) (show (3:ℝ)^m.natAbs ∈ Set.Ioi 0 from by
    rw [Set.mem_Ioi]; positivity) k
  have d : (2:ℕ)^n.natAbs = (3:ℕ)^m.natAbs := by exact_mod_cast c
  have p := (show Even (2:ℕ) by decide).pow_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
  rw [d] at p
  exact Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) by decide).pow) p

theorem concrete {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X Y : E ≃ₗᵢ[ℂ] E} {e : E} {K J : Set ℂ} [CompactSpace K] [CompactSpace J]
    {f : ℝ → ℝ} (a : Chart K U X f (log 2)) (b : Chart J U Y f (log 3))
    (g : Rate f) (h : Source U e) :
    Ahead U e (X e) ∧ Ahead U e (Y e) ↔ ∃ k : ℝ, 0 < k ∧ ∀ x, f x = x*k :=
  a.two_transitions b g h two_three

end ClockFlow.Calibration
