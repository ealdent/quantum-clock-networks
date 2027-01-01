import JetWardLimitGram

/-! # Smooth torus seminorms and the cost of narrowing the pulse -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

abbrev jet (k : ℕ) (f : R) (x : Point) := iteratedFDeriv ℝ k f.val x

def Jets (m : ℕ) (δ : ℝ) (f : R) : Prop :=
  ∀ k ≤ m, ∀ x : Point, ‖jet k f x‖ ≤ δ

theorem jet_smul (k : ℕ) (r : ℝ) (f : R) (x : Point) :
    jet k (r • f) x = r • jet k f x :=
  iteratedFDeriv_const_smul_apply (f := f.val)
    (((smooth f).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem jet_add (k : ℕ) (f g : R) (x : Point) :
    jet k (f+g) x = jet k f x + jet k g x :=
  iteratedFDeriv_add_apply (f := f.val) (g := g.val)
    (((smooth f).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (((smooth g).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

theorem jet_sub (k : ℕ) (f g : R) (x : Point) :
    jet k (f-g) x = jet k f x - jet k g x := by
  rw [sub_eq_add_neg,jet_add,← neg_one_smul ℝ g,jet_smul,neg_one_smul,sub_eq_add_neg]

theorem jet_zero (k : ℕ) (x : Point) : jet k 0 x = 0 := by
  simpa only [zero_smul] using jet_smul k 0 0 x

/-- It suffices to bound the three partial derivatives one order down. -/
theorem jet_step (k : ℕ) (f : R) (x : Point) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ i, ‖jet k (chart.d i f) x‖ ≤ C) :
    ‖jet (k+1) f x‖ ≤ 3*C := by
  rw [jet,← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let d := (iteratedFDeriv ℝ k (fderiv ℝ f.val) x) v
  apply d.opNorm_le_bound (by positivity)
  intro y
  have he : y = ∑ i, y i • TorusSpace.axis i := by
    ext i
    simp [TorusSpace.axis,Finset.sum_apply]
  have hd' (i : Fin 3) : ‖d (TorusSpace.axis i)‖ ≤ C * ∏ j, ‖v j‖ := by
    have he' : d (TorusSpace.axis i) = jet k (chart.d i f) x v :=
      (iteratedFDeriv_clm_apply_const_apply
        (c := fderiv ℝ f.val) (contDiff_infty_iff_fderiv.mp (smooth f)).2
        (WithTop.coe_le_coe.mpr le_top)).symm
    rw [he']
    exact ((jet k (chart.d i f) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd i) (by positivity))
  calc
    ‖d y‖ = ‖∑ i, y i • d (TorusSpace.axis i)‖ := by
      conv_lhs => rw [he,map_sum]
      simp only [map_smul]
    _ ≤ ∑ _i : Fin 3, ‖y‖ * (C * ∏ j, ‖v j‖) := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm y i) (hd' i) (norm_nonneg _) (norm_nonneg _)
    _ = 3*C * (∏ j, ‖v j‖) * ‖y‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

private theorem profile_bound (f : R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f.val x‖ ≤ C := by
  let L := 2 * Real.pi
  let e := fun i => L • TorusSpace.axis i
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:Point)) (b := fun _ => L)).exists_bound_of_continuousOn
    (smooth f).continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,fun x => ?_⟩
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • e 0 - b • e 1 - c • e 2
  have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) L := by
    fin_cases i
    · simpa [y,e,L,TorusSpace.axis,mul_comm] using Ico_subset_Icc_self ha
    · simpa [y,e,L,TorusSpace.axis,mul_comm] using Ico_subset_Icc_self hb
    · simpa [y,e,L,TorusSpace.axis,mul_comm] using Ico_subset_Icc_self hc
  have h : f.val y = f.val x := ((periodic f 2).sub_zsmul_eq c).trans
    (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))
  rw [← h]
  exact (hC y ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩).trans (le_abs_self _)

theorem jet_bound (k : ℕ) (f : R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖jet k f x‖ ≤ C := by
  induction k generalizing f with
  | zero =>
    simpa only [jet,norm_iteratedFDeriv_zero] using profile_bound f
  | succ k ih =>
    choose C hc hC using fun i => ih (chart.d i f)
    refine ⟨3 * ∑ i, C i, mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hc i),
      fun x => jet_step k _ _ (Finset.sum_nonneg fun i _ => hc i) (fun i => ?_)⟩
    exact (hC i x).trans (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i))

#print axioms jet_step
#print axioms jet_bound
end ADM.Quantum.JetWard.Regulated
