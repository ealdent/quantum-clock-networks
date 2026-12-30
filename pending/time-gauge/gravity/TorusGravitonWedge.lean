import TorusGravitonWedgeWindow

/-! # Deterministic traveling-mode averages above the fluctuation threshold

The exact sample-to-frequency-squared ratio grows as n². The squared
weights of the frequency-rescaled average therefore sum to O(n⁻²).
No stochastic independence premise is used by the lattice estimates.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {n m : ℕ}

theorem wedge_counts (hn : 0 < n) :
    ((wedge n).card : ℝ) / ((n:ℝ)^5)^2 = (n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [wedge_card,Nat.cast_pow]
  field_simp

theorem wedge_ratio :
    Tendsto (fun n : ℕ => ((wedge n).card : ℝ) / ((n:ℝ)^5)^2) atTop atTop := by
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).congr'
    ((eventually_gt_atTop (0:ℕ)).mono (fun _ hn => (wedge_counts hn).symm))

theorem wedge_high (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ wedge n, C < siteFreq i := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop C)] with n hn i hi
  exact hn.trans_le (wedge_freq hi).1

/-- Consecutive sets are disjoint even though the radial bands overlap. -/
theorem wedge_distinct (h : n ≠ m) : Disjoint (wedge n) (wedge m) := by
  wlog e : n < m generalizing n m
  · exact (this h.symm (lt_of_le_of_ne (not_lt.mp e) h.symm)).symm
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨u,_,x,hx,rfl⟩ := wedge_mem hi
  obtain ⟨v,_,y,_,he⟩ := wedge_mem hj
  have hb : n^4+n^2 ≤ (n+1)^4 := by
    rw [show (n+1)^4 = n^4+n^2+(4*n^3+5*n^2+4*n+1) by ring]
    exact Nat.le_add_right _ _
  have ht : n^4+n^2 ≤ m^4 := hb.trans (Nat.pow_le_pow_left e 4)
  have hp := congrArg (fun i : Site => i.1.val 0) he
  simp only [Wedge.point,Matrix.cons_val_zero,Nat.cast_inj] at hp
  omega

theorem wedge_variance (hn : 0 < n) :
    ∑ i ∈ wedge n, (((wedge n).card : ℝ)⁻¹ * siteFreq i)^2 ≤ 16 / (n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine le_trans (b:=∑ _i ∈ wedge n, (((wedge n).card:ℝ)⁻¹ * (4*(n:ℝ)^5))^2) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀
      (mul_nonneg (by positivity) (siteFreq_pos _).le)
      (mul_le_mul_of_nonneg_left (wedge_freq hi).2 (by positivity)) _
  rw [Finset.sum_const,nsmul_eq_mul,wedge_card,Nat.cast_pow]
  exact le_of_eq (by field_simp; ring)

theorem wedge_variance_zero :
    Tendsto (fun n : ℕ => ∑ i ∈ wedge n, (((wedge n).card:ℝ)⁻¹ * siteFreq i)^2)
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(16:ℝ))).div_atTop h)
    (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((eventually_gt_atTop 0).mono (fun _ hn => wedge_variance hn))

#print axioms wedge_counts
#print axioms wedge_ratio
#print axioms wedge_high
#print axioms wedge_distinct
#print axioms wedge_variance
#print axioms wedge_variance_zero
#print axioms wedge_cos

end ADM.Quantum.Osgood.Pair
