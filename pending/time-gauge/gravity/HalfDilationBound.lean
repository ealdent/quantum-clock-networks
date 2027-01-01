import HalfDilationAction

/-! # Square-integrable local majorants for the strong derivative -/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000

theorem basis_bound (n : ℕ) (x y : ℝ) (hy : y ∈ Icc (x-1) (x+1)) :
    basis 1 n y ≤ (Real.exp (1/2) * Real.exp 1 ^ n) * basis (Real.exp (-1)) n x := by
  have he : Real.exp (-1) * Real.exp x ≤ Real.exp y := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [hy.1]
  have h : amp 1 y ≤ Real.exp (1/2) * amp (Real.exp (-1)) x := by
    rw [amp,amp,← Real.exp_add,Real.exp_le_exp]
    linarith [hy.2]
  have e : Real.exp y ≤ Real.exp 1 * Real.exp x := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [hy.2]
  rw [basis,basis]
  refine (mul_le_mul h (pow_le_pow_left₀ (Real.exp_pos _).le e n)
    (by positivity) (mul_nonneg (Real.exp_pos _).le (amp_pos _ _).le)).trans_eq ?_
  rw [mul_pow]
  ring

theorem local_bound (p : ℂ[X]) :
    ∃ g : ℝ → ℝ, MemLp g 2 volume ∧ ∀ x y, y ∈ Icc (x-1) (x+1) → ‖raw p y‖ ≤ g x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf,he⟩ := hp
    obtain ⟨g,hg,hi⟩ := hq
    refine ⟨f+g,hf.add hg,fun x y hy => ?_⟩
    rw [raw_add]
    exact (norm_add_le _ _).trans (add_le_add (he x y hy) (hi x y hy))
  | monomial n c =>
    let A := Real.exp (1/2) * Real.exp 1 ^ n
    refine ⟨‖c‖ • A • basis (Real.exp (-1)) n,
      ((basis_mem (Real.exp_pos _) n).const_smul A).const_smul ‖c‖,fun x y hy => ?_⟩
    rw [← C_mul_X_pow_eq_monomial,C_mul',raw_smul,raw_pow,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (basis_pos _ _ _)]
    exact mul_le_mul_of_nonneg_left (basis_bound n x y hy) (norm_nonneg _)

def diff (p : ℂ[X]) (s x : ℝ) := s⁻¹ • (raw p (x+s)-raw p x) - raw (corrected p) x

theorem diff_limit (p : ℂ[X]) (x : ℝ) :
    Tendsto (fun s => diff p s x) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [diff,sub_self] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (raw_deriv p x)).sub_const (raw (corrected p) x)

theorem diff_majorant (p : ℂ[X]) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ x, ‖diff p s x‖^2 ≤ G x := by
  obtain ⟨g,hg,he⟩ := local_bound (corrected p)
  refine ⟨fun x => 4*(g x)^2,?_,?_⟩
  · have h : Integrable (fun x => ‖g x‖^2) :=
      (memLp_two_iff_integrable_sq_norm hg.1).mp hg
    simpa only [Real.norm_eq_abs,sq_abs] using h.const_mul 4
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (show (-1:ℝ) < 0 by norm_num) zero_lt_one),self_mem_nhdsWithin] with s hs hs'
  intro x
  have hbase : ‖raw (corrected p) x‖ ≤ g x := he x x ⟨by linarith,by linarith⟩
  have h := (convex_Icc (x-1) (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (raw_deriv p y).hasDerivWithinAt) (he x)
    (show x ∈ Icc (x-1) (x+1) from ⟨by linarith,by linarith⟩)
    (show x+s ∈ Icc (x-1) (x+1) from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  rw [add_sub_cancel_left] at h
  have hq : ‖s⁻¹ • (raw p (x+s)-raw p x)‖ ≤ g x := by
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (show s ≠ 0 from hs')),mul_comm]
    exact h
  have hl : ‖diff p s x‖ ≤ g x + g x := (norm_sub_le _ _).trans (add_le_add hq hbase)
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (by ring)

#print axioms local_bound
#print axioms diff_majorant
end ADM.Quantum.HalfFock.Dilation
