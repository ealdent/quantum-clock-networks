import GowdyVolumeLimitLaw

/-! # Domination of finite measures by an interval estimate

The cumulative function of the given finite measure is Lipschitz.
Subtracting it from a line of the same slope bound gives the
increasing Stieltjes complement. The two measures then sum to a
constant multiple of Lebesgue measure on every Borel set. -/

noncomputable section
namespace ADM.Gowdy.VolumeAC
open Set MeasureTheory Filter VolumeSharp VolumeLimit
open scoped Topology ENNReal NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {μ : Measure ℝ} {C : ℝ}

private theorem increment [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    μ.real (Iic b) - μ.real (Iic a) = μ.real (Ioc a b) := by
  rw [← Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hab) measurableSet_Iic]

theorem dominated [IsFiniteMeasure μ] (hC : 0 ≤ C)
    (h : ∀ a b : ℝ, a ≤ b → μ.real (Ioc a b) ≤ C * (b-a)) :
    μ ≤ ENNReal.ofReal C • volume := by
  let F (x : ℝ) := μ.real (Iic x)
  have hg {a b : ℝ} (hab : a ≤ b) : 0 ≤ F b - F a ∧ F b - F a ≤ C * (b-a) := by
    unfold F
    rw [increment hab]
    exact ⟨measureReal_nonneg,h a b hab⟩
  have hc : Continuous F := by
    apply LipschitzWith.continuous (K := ⟨C,hC⟩)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (F a) (F b) ≤ C * dist a b
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total a b with ha|ha
    · rw [abs_sub_comm,abs_sub_comm a b,abs_of_nonneg (hg ha).1,abs_of_nonneg (sub_nonneg.mpr ha)]
      exact (hg ha).2
    rw [abs_of_nonneg (hg ha).1,abs_of_nonneg (sub_nonneg.mpr ha)]
    exact (hg ha).2
  let G : StieltjesFunction := {
    toFun := fun a => C*a - F a
    mono' := by
      intro a b hab
      change C*a - F a ≤ C*b - F b
      linarith only [(hg hab).2]
    right_continuous' := fun _ =>
      ((continuous_const.mul continuous_id).sub hc).continuousWithinAt }
  have he : μ + G.measure = ENNReal.ofReal C • (volume : Measure ℝ) := by
    refine Measure.ext_of_Ioc' _ _ ?_ ?_
    · intro a b _
      rw [Measure.add_apply,G.measure_Ioc]
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩
    intro a b hab
    rw [Measure.add_apply,G.measure_Ioc,Measure.smul_apply,smul_eq_mul,Real.volume_Ioc,
      ← ENNReal.ofReal_mul hC,← ofReal_measureReal (measure_ne_top μ (Ioc a b)),
      ← ENNReal.ofReal_add measureReal_nonneg (sub_nonneg.mpr (G.mono hab.le))]
    congr 1
    change μ.real (Ioc a b) + (C*b - μ.real (Iic b) - (C*a - μ.real (Iic a))) = C * (b-a)
    rw [← increment hab.le]
    ring
  exact (Measure.le_add_right le_rfl).trans_eq he

theorem restrict_dominated [IsFiniteMeasure μ] [NoAtoms μ] {l r : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ r → μ.real (Ioc a b) ≤ C * (b-a)) :
    μ.restrict (Icc l r) ≤ ENNReal.ofReal C • volume := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine dominated hC ?_
  intro a b hab
  rw [measureReal_restrict_apply measurableSet_Ioc,Ioc_inter_Ioc]
  change μ.real (Ioc (max a l) (min b r)) ≤ _
  rcases le_total (max a l) (min b r) with he|he
  · exact (h _ _ (le_max_right _ _) he (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_left _ _) (le_max_left _ _)) hC)
  rw [Ioc_eq_empty (not_lt.mpr he),measureReal_empty]
  exact mul_nonneg hC (sub_nonneg.mpr hab)

theorem absolute_of_restrict
    (h : ∀ n : ℕ, μ.restrict (Icc (-(n:ℝ)) n) ≪ volume) : μ ≪ volume := by
  intro s hs
  let K (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  have hc : s = ⋃ n : ℕ, s ∩ K n := by
    refine Subset.antisymm ?_ (iUnion_subset (fun _ => inter_subset_left))
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,hx,abs_le.mp hn.le⟩
  rw [hc]
  apply measure_iUnion_null
  intro n
  rw [← Measure.restrict_apply' (show MeasurableSet (K n) from measurableSet_Icc)]
  exact h n hs

#print axioms dominated
#print axioms restrict_dominated
#print axioms absolute_of_restrict

end ADM.Gowdy.VolumeAC
