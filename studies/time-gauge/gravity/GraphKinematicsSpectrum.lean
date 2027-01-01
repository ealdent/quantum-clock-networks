import GraphKinematicsMarker
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Fourier presence of countably many singular marks

The scalar argument works on any countable absolutely summable spectrum.
A small-o remainder after the leading polynomial rescaling is allowed.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Marker
open MeasureTheory

theorem sum_limit {g : ℕ → ℕ → ℂ} {v : ℕ → ℂ} {b : ℕ → ℝ}
    (hs : Summable b) (hw : ∀ n i, ‖g n i‖ ≤ b i)
    (ht : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => ∑' i, g n i) atTop (𝓝 (∑' i, v i)) := by
  have hi {G : ℕ → ℂ} (h : ∀ i, ‖G i‖ ≤ b i) : Integrable G Measure.count :=
    integrable_count_iff.mpr (hs.of_nonneg_of_le (fun _ => norm_nonneg _) h)
  have hu {G : ℕ → ℂ} (h : ∀ i, ‖G i‖ ≤ b i) :
      (∫ i, G i ∂Measure.count) = ∑' i, G i := by
    rw [integral_countable' (hi h)]
    simp [measureReal_def]
  have hv (i : ℕ) : ‖v i‖ ≤ b i :=
    le_of_tendsto (ht i).norm (Eventually.of_forall fun n => hw n i)
  rw [←hu hv,show (fun n => ∑' i, g n i) = fun n => ∫ i, g n i ∂Measure.count from
    funext fun n => (hu (hw n)).symm]
  exact tendsto_integral_of_dominated_convergence b
    (fun n => (hi (hw n)).aestronglyMeasurable) (integrable_count_iff.mpr hs.norm)
    (fun n => Eventually.of_forall (hw n)) (Eventually.of_forall ht)

def mean (u : ℕ → ℂ) (n : ℕ) := (n:ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k

theorem mean_bound {u : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ k, ‖u k‖ ≤ C) (n : ℕ) : ‖mean u n‖ ≤ C := by
  by_cases hn : n = 0
  · simpa only [hn,mean,Nat.cast_zero,inv_zero,zero_smul,norm_zero] using hc
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [mean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hu i).trans ?_)
  simp

private theorem geometric {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (a : ℂ) :
    Tendsto (mean (fun n => a*z^n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm (a:=fun n : ℕ => (n:ℝ)⁻¹ * (‖a‖*(2/‖z-1‖)))
  · intro n
    rw [mean,←Finset.mul_sum,geom_sum_eq hne,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),norm_mul,norm_div]
    gcongr
    exact (norm_sub_le _ _).trans (by simp [hz]; norm_num)
  · simpa using ht.mul_const (‖a‖*(2/‖z-1‖))

variable {z a : ℕ → ℂ}

def atoms (a z : ℕ → ℂ) (n : ℕ) := ∑' i, a i * z i ^ n

theorem extract (ha : Summable a) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (j : ℕ) :
    Tendsto (mean (fun n => atoms a z n / (z j)^n)) atTop (𝓝 (a j)) := by
  let U (n i : ℕ) := a i * (z i/z j)^n
  have hU (n i) : ‖U n i‖ ≤ ‖a i‖ := by simp [U,norm_pow,hz]
  have h₁ : ∀ i, Tendsto (fun n => mean (fun k => U k i) n) atTop
      (𝓝 (if i=j then a i else 0)) := by
    intro i
    have hne : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    split
    · rename_i h
      subst i
      simpa only [U,div_self hne,one_pow,mul_one,mean] using
        (tendsto_const_nhds (x:=a j) (f:=atTop (α:=ℕ))).cesaro_smul
    · rename_i h
      exact geometric (by rw [norm_div,hz,hz,div_one])
        (mt (div_eq_one_iff_eq hne).mp (fun e => h (hinj e))) (a i)
  have h₂ := sum_limit (g:=fun n i => mean (fun k => U k i) n) ha.norm
    (fun n i => mean_bound (norm_nonneg _) (fun k => hU k i) n) h₁
  rw [tsum_eq_single j (by intro i hi; simp [hi]),if_pos rfl] at h₂
  refine h₂.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [mean]
  simp only [Complex.real_smul]
  rw [tsum_mul_left, Summable.tsum_finsetSum (f:=U)
    (fun k _ => Summable.of_norm_bounded ha.norm (hU k))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [atoms,div_eq_mul_inv,←tsum_mul_right]
  apply tsum_congr
  intro i
  unfold U
  rw [div_pow,div_eq_mul_inv,mul_assoc]

end Marker
#print axioms Marker.extract
end ADM.GraphKinematics
