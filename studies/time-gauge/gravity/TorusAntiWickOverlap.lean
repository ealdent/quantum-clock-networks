import TorusAntiWickFrame

/-! # Exact coherent overlap and continuity of the state map -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

private theorem complex_sum_integral {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {f : α → ℂ} (hf : Integrable f Measure.count) :
    HasSum f (∫ a, f a ∂Measure.count) := by
  have h := (integrable_count_iff.mp hf).of_norm
  simpa [integral_countable' hf,Measure.real_def] using h.hasSum

variable {ι : Type} [Fintype ι]

private theorem complex_product_exp (v : ι → ℂ) :
    HasSum (fun n : ι → ℕ => ∏ i, (v i)^n i / ((n i).factorial:ℂ))
      (Complex.exp (∑ i, v i)) := by
  have hp : Measure.pi (fun _ : ι => (Measure.count : Measure ℕ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro a
    conv_lhs => rw [← univ_pi_singleton a,Measure.pi_pi]
    simp
  let g (i : ι) (n : ℕ) := (v i)^n / (n.factorial:ℂ)
  have h (i : ι) : (∫ n, g i n ∂Measure.count) = Complex.exp (v i) := by
    have hg : Integrable (g i) Measure.count :=
      integrable_count_iff.mpr (NormedSpace.expSeries_div_summable ℂ (v i)).norm
    rw [← (complex_sum_integral hg).tsum_eq,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  have e : (∫ n : ι → ℕ, ∏ i, g i (n i) ∂Measure.count) = Complex.exp (∑ i, v i) := by
    rw [← hp,integral_fintype_prod_eq_prod g,Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => h i
  rw [← e]
  apply complex_sum_integral
  by_contra hn
  exact Complex.exp_ne_zero _ (e.symm.trans (integral_undef hn))

variable [DecidableEq ι]

def envelope (z : ι → ℂ) : ℝ := Real.exp (-(∑ i, ‖z i‖^2)/2)

theorem pair_coeff (z w : ι → ℂ) (μ : Multiset ι) :
    phi μ w * conj (phi μ z) = (envelope w : ℂ) * (envelope z : ℂ) *
      ∏ i, (w i * conj (z i))^μ.count i / ((μ.count i).factorial:ℂ) := by
  have hw : (weight μ : ℂ) * (weight μ : ℂ) = ∏ i, ((μ.count i).factorial:ℂ) := by
    rw [← Complex.ofReal_mul,weight,Real.mul_self_sqrt
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    push_cast
    rfl
  simp only [phi,envelope,coherentCoeff,map_mul,map_div₀,Complex.conj_ofReal,
    mono_prod,map_prod,map_pow,mul_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,← hw]
  ring

theorem overlap (z w : ι → ℂ) :
    ⟪coherent z,coherent w⟫_ℂ = (envelope w : ℂ) * (envelope z : ℂ) *
      Complex.exp (∑ i, w i * conj (z i)) := by
  let e : Multiset ι ≃ (ι → ℕ) := Multiset.toFinsupp.toEquiv.trans Finsupp.equivFunOnFinite
  have h := (e.hasSum_iff.mpr (complex_product_exp (fun i => w i * conj (z i)))).mul_left
    ((envelope w : ℂ) * (envelope z : ℂ))
  exact (point_sum (coherent w) z).unique (h.congr_fun fun μ => pair_coeff z w μ)

theorem kernel_sq (z w : ι → ℂ) :
    ‖⟪coherent z,coherent w⟫_ℂ‖^2 = Real.exp (-(∑ i, ‖w i-z i‖^2)) := by
  rw [overlap,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,envelope,envelope,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _),Complex.norm_exp,← Real.exp_add,← Real.exp_add,
    ← Real.exp_nat_mul,Complex.re_sum]
  congr 1
  simp_rw [norm_sub_sq (𝕜:=ℂ),RCLike.inner_apply,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [RCLike.re_to_complex]
  have he (i : ι) : (z i * conj (w i)).re = (w i * conj (z i)).re := by
    simp [Complex.mul_re]; ring
  simp_rw [he]
  push_cast
  ring

theorem coherent_continuous : Continuous (coherent (ι:=ι)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hh : Continuous (fun w : ι → ℂ => ‖coherent w - coherent z‖^2) := by
    simp_rw [norm_sub_sq (𝕜:=ℂ),coherent_norm,overlap,envelope]
    fun_prop
  have he := (hh.tendsto z).sqrt
  simpa only [sub_self,norm_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (le_refl 0)] using he

#print axioms overlap
#print axioms kernel_sq
#print axioms coherent_continuous

end ADM.Quantum.AntiWick
