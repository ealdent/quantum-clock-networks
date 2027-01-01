import GowdyOperatorBurst

/-!
# The instantaneous mean has no vacuum fluctuation vector
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)

/-- Actual one-site action on the physical vacuum, with c per real harmonic. -/
def vacuumTerm (F : Form) (c : ℝ) (i : ℕ) : fixed :=
  (2 * ((F.mean - c : ℝ):ℂ)) • Physical.vacuum + (2 * F.pair) • physicalPair i

theorem vacuumTerm_val (F : Form) (c : ℝ) (i : ℕ) :
    (vacuumTerm F c i).val = localAct F c rest i := (rest_action F c i).symm

theorem pair_orthogonal (i : ℕ) : ⟪Physical.vacuum,physicalPair i⟫_ℂ = 0 :=
  vacuum_orthogonal i

theorem pair_orthogonal' (i : ℕ) : ⟪physicalPair i,Physical.vacuum⟫_ℂ = 0 := by
  rw [←inner_conj_symm,pair_orthogonal,map_zero]

theorem vacuumTerm_pair (F : Form) (c : ℝ) (i j : ℕ) :
    ⟪physicalPair i,vacuumTerm F c j⟫_ℂ = if i = j then 2 * F.pair else 0 := by
  rw [vacuumTerm,inner_add_right,inner_smul_right,inner_smul_right,pair_orthogonal',
    orthonormal_iff_ite.mp physicalPair_orthonormal]
  split_ifs <;> ring

/-- The arbitrary scalar may be complex and may depend on the cutoff. -/
def instant (s t : ℝ) (N : ℕ) (c : ℂ) : fixed :=
  (∑ i ∈ range N, vacuumTerm (raw (freq i) s t) 0 i) - c • Physical.vacuum

theorem instant_pair (s t : ℝ) (N i : ℕ) (c : ℂ) (hi : i < N) :
    ⟪physicalPair i,instant s t N c⟫_ℂ = 2 * (raw (freq i) s t).pair := by
  rw [instant,inner_sub_right,inner_smul_right,pair_orthogonal',mul_zero,sub_zero,inner_sum,
    sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [vacuumTerm_pair,if_pos rfl]
  · intro j _ h
    rw [vacuumTerm_pair,if_neg h.symm]

theorem instant_mean (s t : ℝ) (N : ℕ) (c : ℂ) :
    ⟪Physical.vacuum,instant s t N c⟫_ℂ =
      (∑ i ∈ range N, 2 * ((raw (freq i) s t).mean : ℂ)) - c := by
  have hv : ⟪Physical.vacuum,Physical.vacuum⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,vacuum_unit]
    norm_num
  simp only [instant,inner_sub_right,inner_sum,inner_smul_right,vacuumTerm,inner_add_right,
    pair_orthogonal,hv,sub_zero,mul_one,mul_zero,add_zero]

def vacuumVariance (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, ‖2 * (raw (freq i) s t).pair‖^2

theorem instant_decompose (s t : ℝ) (N : ℕ) (c : ℂ) :
    instant s t N c =
      ⟪Physical.vacuum,instant s t N c⟫_ℂ • Physical.vacuum +
        ∑ i ∈ range N, (2 * (raw (freq i) s t).pair) • physicalPair i := by
  rw [instant_mean]
  simp only [instant,vacuumTerm,sum_add_distrib,sub_zero,sub_smul,sum_smul]
  abel

theorem pythagoras (x y : fixed) (h : ⟪x,y⟫_ℂ = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

theorem instant_variance (s t : ℝ) (N : ℕ) (c : ℂ) :
    ‖instant s t N c‖^2 = ‖⟪Physical.vacuum,instant s t N c⟫_ℂ‖^2 + vacuumVariance s t N := by
  have h := physicalPair_orthonormal.orthogonalFamily.norm_sum
    (fun i => 2 * (raw (freq i) s t).pair) (range N)
  simp only [LinearIsometry.toSpanSingleton_apply] at h
  conv_lhs => rw [instant_decompose s t N c]
  rw [pythagoras,norm_smul,vacuum_unit,mul_one,h]
  · rfl
  · simp only [inner_smul_left,inner_sum,inner_smul_right,pair_orthogonal,mul_zero,
      sum_const_zero]

variable {s t : ℝ}

theorem no_instant_vector (hs : 0 < s) (ht : 0 < t) :
    ¬∃ v : fixed, ∀ i, ⟪physicalPair i,v⟫_ℂ = 2 * (raw (freq i) s t).pair := by
  rintro ⟨v,hv⟩
  have h := physicalPair_orthonormal.inner_products_summable v
  apply pair_not_summable hs ht
  refine (h.mul_left (1/4:ℝ)).congr ?_
  intro i
  rw [hv,norm_mul,Complex.norm_ofNat]
  ring

theorem no_weak_limit (hs : 0 < s) (ht : 0 < t) (c : ℕ → ℂ) :
    ¬∃ v : fixed, ∀ w : fixed, Tendsto (fun n => ⟪w,instant s t n (c n)⟫_ℂ)
      atTop (𝓝 ⟪w,v⟫_ℂ) := by
  rintro ⟨v,hv⟩
  refine no_instant_vector hs ht ⟨v,fun i => tendsto_nhds_unique (hv (physicalPair i)) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (instant_pair _ _ _ _ _ hn).symm

theorem variance_diverges (hs : 0 < s) (ht : 0 < t) :
    Tendsto (vacuumVariance s t) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => sq_nonneg _)).mp
  intro h
  apply pair_not_summable hs ht
  refine (h.mul_left (1/4:ℝ)).congr ?_
  intro i
  rw [norm_mul,Complex.norm_ofNat]
  ring

theorem instant_diverges (hs : 0 < s) (ht : 0 < t) (c : ℕ → ℂ) :
    Tendsto (fun n => ‖instant s t n (c n)‖) atTop atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [(variance_diverges hs ht).eventually (eventually_ge_atTop (C^2))] with n hn
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [instant_variance]
  exact hn.trans (le_add_of_nonneg_left (sq_nonneg _))

#print axioms vacuumTerm_val
#print axioms vacuumTerm_pair
#print axioms instant_pair
#print axioms instant_mean
#print axioms instant_decompose
#print axioms instant_variance
#print axioms no_instant_vector
#print axioms no_weak_limit
#print axioms variance_diverges
#print axioms instant_diverges
end ADM.Gowdy.Operator
