import TorusPacketMarginal

/-! # An exponential deviation bound at arbitrary positive Planck parameter -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Fixed

theorem gaussian_exponential {ι : Type} [Fintype ι] :
    (∫ y : ι → ℂ, Real.exp ((∑ i, ‖y i‖^2)/2) ∂law ι) = 2 ^ Fintype.card ι := by
  let g : (ι → ℂ) → ℝ := fun y => Real.exp (-(∑ i, ‖y i‖^2))
  have hm : (∫ y, g y ∂area ι) = 1 := by
    simpa [g,Measure.real_def] using
      (gaussian_integral (fun _ : ι → ℂ => (1:ℝ))).symm
  have ht (y : ι → ℂ) : Real.exp ((∑ i, ‖y i‖^2)/2) * Real.exp (-(∑ i, ‖y i‖^2)) =
      g ((Real.sqrt 2)⁻¹ • y) := by
    simp only [g,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),← Finset.mul_sum,← Real.exp_add]
    congr 1
    ring
  rw [gaussian_integral]
  simp_rw [ht]
  rw [area_integral,Measure.integral_comp_inv_smul_of_nonneg volume g (Real.sqrt_nonneg 2),
    Module.finrank_pi_fintype]
  simp only [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]
  rw [mul_comm (Fintype.card ι) 2,pow_mul,Real.sq_sqrt (by norm_num),mul_left_comm]
  rw [area_integral,smul_eq_mul] at hm
  rw [hm,mul_one]

theorem gaussian_tail {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    (∫ y : ι → ℂ, (if r ≤ ‖y‖ then 1 else 0 : ℝ) ∂law ι) ≤
      Real.exp (-r^2/2) * 2 ^ Fintype.card ι := by
  have hi : Integrable (fun y : ι → ℂ => Real.exp ((∑ i, ‖y i‖^2)/2)) (law ι) := by
    by_contra hx
    exact (show (0:ℝ) < 2 ^ Fintype.card ι by positivity).ne
      ((integral_undef hx).symm.trans gaussian_exponential)
  rw [← gaussian_exponential,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by dsimp only [Pi.zero_apply]; split <;> norm_num)
    (hi.const_mul _) (ae_of_all _ fun y => ?_)
  dsimp only
  split
  · rename_i hy
    have hs : r ^ 2 ≤ ∑ i, ‖y i‖^2 := by
      apply (Real.le_sqrt hr (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
      refine hy.trans ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_)
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun j => ‖y j‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith
  · positivity

variable {α : Labels} {U : Set Labels} {δ : ℝ}

theorem away
    (hu : ∀ y : Labels, ‖α ∘ embed S - y ∘ embed S‖ < δ → y ∈ U)
    {h : ℝ} (hh : 0 < h) {f : Labels → ℝ} (hb : ∀ y, |f y| ≤ 1)
    (hf : ∀ y, Real.sqrt h • y ∈ U → f y = 0) (y : Labels) :
    f y ≤ far (label α h ∘ embed S) (δ / Real.sqrt h) (y ∘ embed S) := by
  unfold far
  split
  · exact (le_abs_self _).trans (hb _)
  rename_i hn
  have hs := Real.sqrt_pos.mpr hh
  have hd := (lt_div_iff₀ hs).mp (lt_of_not_ge hn)
  rw [mul_comm,← Real.norm_of_nonneg hs.le,← norm_smul,smul_sub] at hd
  have he : Real.sqrt h • (label α h ∘ embed S) = α ∘ embed S := by
    change Real.sqrt h • ((Real.sqrt h)⁻¹ • (α ∘ embed S)) = _
    rw [smul_inv_smul₀ hs.ne']
  rw [he] at hd
  exact (hf y (hu _ hd)).le

theorem unprojected_event (ha : SquareSummable α) (hδ : 0 < δ)
    (hu : ∀ y : Labels, ‖α ∘ embed S - y ∘ embed S‖ < δ → y ∈ U)
    {h : ℝ} (hh : 0 < h) {f : Labels → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1)
    (he : ∀ y, Real.sqrt h • y ∈ U → f y = 0) :
    (⟪original α ha h,operator f hf hb (original α ha h)⟫_ℂ).re ≤
      Real.exp (-(δ^2/2) / h) * 2 ^ Fintype.card (Mode S) := by
  let z := label α h ∘ embed S
  let r := δ / Real.sqrt h
  refine le_trans (operator_mono f hf hb (cylinder_measurable (far_measurable z r))
    (cylinder_bound (far_bound z r)) (away hu hh hb he) (original α ha h)) ?_
  rw [original,marginal_diagonal (far z r) (far_measurable z r) (far_bound z r) (label_sum ha h)]
  have hx := gaussian_tail (ι:=Mode S) (show 0 ≤ r by unfold r; positivity)
  have hr : -r^2/2 = -(δ^2/2)/h := by
    rw [show r = δ / Real.sqrt h from rfl,div_pow,Real.sq_sqrt hh.le]
    ring
  rw [hr] at hx
  simpa only [z,far,sub_sub_cancel] using hx

#print axioms gaussian_exponential
#print axioms gaussian_tail
#print axioms unprojected_event
end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
