import TorusAntiWickBase

/-! # Coherent states have unit norm at every phase point -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

private theorem sum_integral {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {f : α → ℝ} (hf : Integrable f Measure.count) :
    HasSum f (∫ a, f a ∂Measure.count) := by
  have h := (integrable_count_iff.mp hf).of_norm
  simpa [integral_countable' hf,Measure.real_def] using h.hasSum

variable {ι : Type} [Fintype ι]

private theorem product_exp (v : ι → ℝ) :
    HasSum (fun n : ι → ℕ => ∏ i, (v i)^n i / ((n i).factorial:ℝ))
      (Real.exp (∑ i, v i)) := by
  have hp : Measure.pi (fun _ : ι => (Measure.count : Measure ℕ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro a
    conv_lhs => rw [← univ_pi_singleton a,Measure.pi_pi]
    simp
  let g (i : ι) (n : ℕ) := (v i)^n / (n.factorial:ℝ)
  have h (i : ι) : (∫ n, g i n ∂Measure.count) = Real.exp (v i) := by
    have hg : Integrable (g i) Measure.count :=
      integrable_count_iff.mpr (NormedSpace.expSeries_div_summable ℝ (v i)).norm
    rw [← (sum_integral hg).tsum_eq,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have e : (∫ n : ι → ℕ, ∏ i, g i (n i) ∂Measure.count) = Real.exp (∑ i, v i) := by
    rw [← hp,integral_fintype_prod_eq_prod g,Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => h i
  rw [← e]
  apply sum_integral
  by_contra hn
  exact (Real.exp_pos _).ne ((integral_undef hn).symm.trans e)

variable [DecidableEq ι]

theorem phi_sum (z : ι → ℂ) : HasSum (fun μ : Multiset ι => ‖phi μ z‖^2) 1 := by
  let e : Multiset ι ≃ (ι → ℕ) := Multiset.toFinsupp.toEquiv.trans Finsupp.equivFunOnFinite
  have h := (e.hasSum_iff.mpr (product_exp (fun i => ‖z i‖^2))).mul_left
    (Real.exp (-(∑ i, ‖z i‖^2)))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  refine h.congr_fun fun μ => ?_
  rw [phi_squared]
  rfl

theorem phi_partial (z : ι → ℂ) (E : Finset (Multiset ι)) :
    ∑ μ ∈ E, ‖phi μ z‖^2 ≤ 1 :=
  ((phi_sum z).summable.sum_le_tsum E (fun _ _ => sq_nonneg _)).trans_eq (phi_sum z).tsum_eq

def coherent (z : ι → ℂ) : Fock ι :=
  ⟨fun μ => phi μ z,memℓp_gen (by simpa using (phi_sum z).summable)⟩

@[simp] theorem coherent_apply (z : ι → ℂ) (μ : Multiset ι) : coherent z μ = phi μ z := rfl

@[simp] theorem coherent_norm (z : ι → ℂ) : ‖coherent z‖ = 1 := by
  have h : ‖coherent z‖^2 = 1 := by
    have e := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (coherent z)
    simpa [(phi_sum z).tsum_eq] using e
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem basis_left (μ : Multiset ι) (x : Fock ι) : ⟪basis ι μ,x⟫_ℂ = x μ :=
  ((basis ι).repr_apply_apply x μ).symm

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem basis_right (μ : Multiset ι) (x : Fock ι) : ⟪x,basis ι μ⟫_ℂ = conj (x μ) := by
  rw [← inner_conj_symm,basis_left]

#print axioms phi_sum
#print axioms coherent_norm

end ADM.Quantum.AntiWick
