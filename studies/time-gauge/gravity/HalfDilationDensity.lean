import HalfDilationSeries
import HalfDilationAction

/-! # Polynomial density by Fourier uniqueness
A vector orthogonal to all polynomial insertions would give a density
with every oscillatory moment zero at frequency zero. Taylor continuation
moves this to arbitrary frequency. The log change of variables then
reduces the problem to Fourier uniqueness on the ordinary real line.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Gowdy.Weyl Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000

private theorem fourier_exp_zero {f : ℝ → ℂ} (hf : Integrable f)
    (hz : ∀ u : ℝ, (∫ x : ℝ, phase (u * Real.exp x)*f x) = 0) :
    ∀ᵐ x ∂volume, f x = 0 := by
  let g := fun t : ℝ => t⁻¹ • f (Real.log t)
  have he (x : ℝ) : Real.exp x • g (Real.exp x) = f x := by
    unfold g
    rw [Real.log_exp,smul_inv_smul₀ (Real.exp_pos _).ne']
  have hi : IntegrableOn g (Ioi 0) := by
    rw [exp_integrable]
    simpa only [he] using hf
  have hi' : Integrable ((Ioi 0).indicator g) := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have hk : ∀ᵐ t ∂volume, (Ioi 0).indicator g t = 0 := by
    refine fourier_zero hi' ?_
    intro u
    have e : (fun t : ℝ => phase (u*t) * (Ioi 0).indicator g t) =
        (Ioi 0).indicator (fun t : ℝ => phase (u*t) * g t) := by
      funext t
      by_cases h : t ∈ Ioi (0:ℝ) <;> simp [h]
    rw [e,integral_indicator measurableSet_Ioi,exp_integral]
    simpa only [← mul_smul_comm,he] using hz u
  have hnorm : (∫ x : ℝ, ‖f x‖) = 0 := by
    calc
      _ = ∫ t in Ioi 0, ‖g t‖ := by
        rw [exp_integral]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [← he x,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos x),smul_eq_mul]
      _ = ∫ _t : ℝ, (0:ℝ) := by
        rw [← integral_indicator measurableSet_Ioi]
        apply integral_congr_ae
        filter_upwards [hk] with x hx
        by_cases h : x ∈ Ioi (0:ℝ)
        · rw [indicator_of_mem h] at hx
          rw [indicator_of_mem h,hx,norm_zero]
        · exact indicator_of_notMem h _
      _ = 0 := integral_zero _ _
  have hm := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (f x)) hf.norm).mp hnorm
  filter_upwards [hm] with x hx
  exact norm_eq_zero.mp hx

def ZeroMoments (h : H) (d : ℕ) (u : ℝ) : Prop :=
  ∀ n : ℕ, (∫ x, freqKernel h u (d+n) x) = 0

theorem ZeroMoments.advance {h : H} {d : ℕ} {u v : ℝ} (hu : ZeroMoments h d u)
    (hv : |v| < 1/2) : ZeroMoments h d (u+v) := by
  intro n
  have e := frequency_series h u v (d+n) hv
  simp_rw [Nat.add_assoc d n,hu _,mul_zero] at e
  exact e.unique hasSum_zero

theorem ZeroMoments.all {h : H} {d : ℕ} (h0 : ZeroMoments h d 0) (u : ℝ) :
    ZeroMoments h d u := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*|u|)
  have hm' : 0 < (m:ℝ) := by linarith [abs_nonneg u]
  let v := u/m
  have hv : |v| < 1/2 := by
    rw [show v = u/m from rfl,abs_div,abs_of_pos hm',div_lt_iff₀ hm']
    linarith
  have he (n : ℕ) : ZeroMoments h d (n*v) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul] using h0
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ih.advance hv
  have e := he m
  rwa [show (m:ℝ)*v = u from mul_div_cancel₀ _ hm'.ne'] at e

theorem powers_total (d : ℕ) (h : H)
    (h0 : ∀ n : ℕ, ⟪h,J (X^(d+n))⟫_ℂ = 0) : h = 0 := by
  have hz : ZeroMoments h d 0 := by
    intro n
    refine Eq.trans ?_ (h0 n)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [J_ae (X^(d+n))] with x hx
    rw [hx,raw_pow,freqKernel,zero_mul,phase_zero,one_mul,RCLike.inner_apply]
  have ht : ∀ᵐ x ∂volume, freqKernel h 0 d x = 0 := by
    apply fourier_exp_zero (freq_int _ _ _)
    intro u
    simpa only [freqKernel,zero_mul,phase_zero,one_mul,mul_assoc,add_zero]
      using hz.all u 0
  apply Lp.ext
  filter_upwards [ht,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hy
  have e := congrArg norm hx
  rw [freq_norm,norm_zero] at e
  exact (norm_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (basis_pos _ _ _).ne')).trans hy.symm

theorem J_dense : DenseRange J := by
  let K := LinearMap.range J
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    exact powers_total 0 y (fun n =>
      (K.mem_orthogonal' y).mp hy _ ⟨X^(0+n),rfl⟩)
  intro x
  change x ∈ closure (K : Set H)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,he,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

#print axioms ZeroMoments.all
#print axioms powers_total
#print axioms J_dense
end ADM.Quantum.HalfFock.Dilation
