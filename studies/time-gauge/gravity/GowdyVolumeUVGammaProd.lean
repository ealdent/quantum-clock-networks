import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import GowdyWeylAction

/-! # Characteristic product for centered exponential modes -/

noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open Weyl (phase phase_cont phase_zero phase_add)
open Filter
open scoped Topology
set_option maxHeartbeats 850000

private theorem phase_prod (x : ℝ) (N : ℕ) :
    (∏ n ∈ Finset.range N, phase (-(x/((n:ℝ)+1)))) = phase (-(x * harmonic N)) := by
  induction N with
  | zero => simp [phase_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,← phase_add,harmonic_succ,Rat.cast_add,Rat.cast_inv,
      Rat.cast_natCast,Nat.cast_succ,div_eq_mul_inv,mul_add,neg_add]

private theorem inverse_prod (x : ℝ) (N : ℕ) :
    (∏ n ∈ Finset.range N, (1 - Complex.I * ((x/((n:ℝ)+1):ℝ):ℂ))⁻¹) =
      (N.factorial:ℂ) / ∏ n ∈ Finset.range N, (1 - Complex.I*(x:ℂ) + n) := by
  have he (n : ℕ) :
      (1 - Complex.I * ((x/((n:ℝ)+1):ℝ):ℂ))⁻¹ =
        (↑(n+1:ℕ):ℂ) / (1 - Complex.I*(x:ℂ) + n) := by
    conv_rhs => rw [← inv_div]
    congr 1
    push_cast
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  simp_rw [he]
  rw [Finset.prod_div_distrib,← Nat.cast_prod,Finset.prod_range_add_one_eq_factorial]

private theorem cpow_phase (x : ℝ) {N : ℕ} (hN : N ≠ 0) :
    (N:ℂ)^(1 - Complex.I*(x:ℂ)) = (N:ℂ) * phase (-(x * Real.log N)) := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Complex.cpow_def_of_ne_zero hn,mul_sub,mul_one,sub_eq_add_neg,Complex.exp_add,
    Complex.exp_log hn,phase,Complex.ofReal_neg,Complex.ofReal_mul,Complex.natCast_log]
  congr 2
  ring

private theorem finite_prod (x : ℝ) {N : ℕ} (hN : N ≠ 0) :
    (∏ n ∈ Finset.range (N+1), phase (-(x/((n:ℝ)+1))) *
      (1 - Complex.I * ((x/((n:ℝ)+1):ℝ):ℂ))⁻¹) =
    phase (-(x * ((harmonic (N+1):ℝ) - Real.log N))) *
      (((N:ℂ)/((N:ℂ)+1))⁻¹ * Complex.GammaSeq (1 - Complex.I*(x:ℂ)) N) := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hp : phase (-(x * (harmonic (N+1):ℝ))) =
      phase (-(x * ((harmonic (N+1):ℝ) - Real.log N))) * phase (-(x*Real.log N)) := by
    rw [← phase_add]
    congr 1
    ring
  rw [Finset.prod_mul_distrib,phase_prod,inverse_prod,hp,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,inv_div,Complex.GammaSeq,cpow_phase x hN,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc]
  congr 1
  field_simp

theorem centered_product (x : ℝ) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N,
      phase (-(x/((n:ℝ)+1))) * (1 - Complex.I * ((x/((n:ℝ)+1):ℝ):ℂ))⁻¹)
    atTop (𝓝 (phase (-(x*Real.eulerMascheroniConstant)) * Complex.Gamma (1 - Complex.I*(x:ℂ)))) := by
  have hh : Tendsto (fun N : ℕ => (harmonic (N+1):ℝ) - Real.log N)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_succ,
      Rat.cast_one,add_zero,one_div,sub_add_eq_add_sub] using h
  have hp := (phase_cont.tendsto _).comp (hh.const_mul x).neg
  have hr := (tendsto_natCast_div_add_atTop (1:ℂ)).inv₀ one_ne_zero
  have hg := hr.mul (Complex.GammaSeq_tendsto_Gamma (1 - Complex.I*(x:ℂ)))
  rw [inv_one,one_mul] at hg
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (hp.mul hg).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (finite_prod x hn).symm

#print axioms centered_product

end ADM.Gowdy.VolumeUVGamma
