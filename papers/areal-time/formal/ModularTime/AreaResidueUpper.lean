import ModularTime.AreaResidueLower

/-! Test preparations. Explicit feasible residues for wide, intermediate
and fine lattices, including the rounding bound integrated without a cutoff error. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseLattice
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {s d : ℝ}

theorem constant_ready (hd : 1 ≤ d) : Ready 1 1 d 1 :=
  ⟨by norm_num,le_rfl,by linarith,⟨by norm_num,hd⟩,by norm_num; linarith⟩

theorem constant_price (d : ℝ) : price 1 1 d 1 = 2 := by
  rw [exact_one]
  norm_num

theorem diagonal (hs : s ∈ Icc (0:ℝ) 1) (d : ℝ) :
    price s s d 1 = 2*s+d*(1-s) := by
  rw [exact_one,← sq,sqrt_sq hs.1,max_eq_left (sub_nonneg.mpr hs.2)]
  ring

theorem intermediate (hd : 3/4 ≤ d) (hu : d < 2) :
    Ready (3/4) (3/4) d 1 ∧ price (3/4) (3/4) d 1 < 2 := by
  constructor
  · exact ⟨by norm_num,by norm_num,by linarith,⟨by norm_num,hd⟩,
      by push_cast; linarith⟩
  rw [diagonal ⟨by norm_num,by norm_num⟩]
  linarith

theorem rounded {n : ℕ} (h : Ready (1/2) 0 d n) :
    price (1/2) 0 d n ≤ 1/2+2/3+d := by
  let f := fun u : ℝ => 1/2+u^2/(1/2)+d
  let F := fun u : ℝ => u/2+2*u^3/3+d*u
  have hd (u : ℝ) : HasDerivAt F (f u) u := by
    convert (((hasDerivAt_id' u).div_const 2).add
      (((hasDerivAt_pow 3 u).const_mul 2).div_const 3)).add
      ((hasDerivAt_id' u).const_mul d) using 1
    unfold f
    norm_num
    ring
  have hf : Continuous f := by unfold f; fun_prop
  rw [price_eq]
  apply le_trans (intervalIntegral.integral_mono_on zero_le_one (lift_int _ _ _ _)
    (hf.intervalIntegrable _ _) (fun _ hu => lift_upper h hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hf.intervalIntegrable _ _)]
  unfold F
  linarith

theorem fine (hd : 0 < d) (hu : d ≤ 3/4) :
    ∃ n, Ready (1/2) 0 d n ∧ price (1/2) 0 d n < 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/d)
  have hh := (div_lt_iff₀ hd).mp hn
  have hr : Ready (1/2) 0 d n :=
    ⟨by norm_num,by norm_num,hd,⟨le_rfl,hd.le⟩,by linarith⟩
  exact ⟨n,hr,by linarith only [rounded hr,hu]⟩

theorem transition (hd : 0 < d) :
    (∀ s r n, Ready s r d n → 2 ≤ price s r d n) ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra! hu
    rcases le_total d (3/4) with h₁|h₁
    · obtain ⟨n,hr,hp⟩ := fine hd h₁
      exact hp.not_ge (h _ _ _ hr)
    exact (intermediate h₁ hu).2.not_ge (h _ _ _ (intermediate h₁ hu).1)
  intro ht s r n hr
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (plateau hr ht)

end ModularTime.Gowdy.HistoryReader.PhaseLattice
