import TorusShearVacGrowth

/-! # An upper factorial envelope from real analyticity alone -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open scoped ENNReal

private theorem deriv_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E ℂ) (n : ℕ) :
    ‖p.derivSeries n‖ ≤ ((n:ℝ)+1) * ‖p (n+1)‖ := by
  apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (by simp))).trans
  rw [FormalMultilinearSeries.changeOriginSeries]
  apply (norm_sum_le _ _).trans
  have h : (1+n).choose n = n+1 := by
    rw [add_comm,Nat.choose_succ_self_right]
  simp only [p.norm_changeOriginSeriesTerm,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset_len,Fintype.card_fin,h,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [add_comm 1 n]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {o : Phase ι} {f : Phase ι → ℂ}

theorem raw_bound (l : Label ι) {p : FormalMultilinearSeries ℝ (Phase ι) ℂ}
    {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p o R) (n : ℕ) :
    ‖raw l o f n‖ ≤ (‖probe l‖+1)^n * (n.factorial:ℝ) * ‖p n‖ := by
  induction n generalizing f p with
  | zero =>
    rw [raw_zero,← hf.coeff_zero 0]
    simp
  | succ n ih =>
    rw [raw_step,D_probe]
    apply (ih ((probe l).comp_hasFPowerSeriesOnBall hf.fderiv)).trans
    have hb : ‖((probe l).compFormalMultilinearSeries p.derivSeries) n‖ ≤
        (‖probe l‖ + 1) * (((n:ℝ)+1) * ‖p (n+1)‖) :=
      (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul (by simp) (deriv_bound p n) (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring

theorem entry_bound (i : ι) (r : ℝ) (hf : AnalyticAt ℝ f (origin r)) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n : ℕ,
      ‖entry f r (Multiset.replicate n i) 0‖ ≤ C * A^n * Real.sqrt (n.factorial:ℝ) := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨C,A,hC,hA,h⟩ := p.le_mul_pow_of_radius_pos (hp.r_pos.trans_le hp.r_le)
  refine ⟨C,(‖probe (i,true)‖ + 1) * A,hC,by positivity,fun n => ?_⟩
  have hh : ContDiffAt ℝ ∞ f (origin r) :=
    (show AnalyticAt ℝ f (origin r) from ⟨p,R,hp⟩).contDiffAt
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [entry_repeat i r hh,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.mpr hn),
    mul_assoc _ (Real.sqrt _) (Real.sqrt _),Real.mul_self_sqrt hn.le]
  apply (raw_bound _ hp n).trans
  refine (mul_le_mul_of_nonneg_left (h n) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

#print axioms raw_bound
#print axioms entry_bound

end ADM.Quantum.TorusShearVac
