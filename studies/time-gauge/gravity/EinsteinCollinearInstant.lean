import EinsteinCollinearForcing
import TensorCubicEinstein

/-! # The instantaneous spatial cutoff cannot converge on the vacuum

One explicit family of triangles already forces the norm to diverge
through every exhaustive finite site cutoff. The proof permits either
sign of the background expansion, including zero. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

open HJ.Flow.DeSitter.Torus
open TensorForm (Ray forward_ne Forward)
open HJ.TensorCubic (planeMode V signs forcing forcing_eq V_phase)
open HJ.Flow (size size_pos)
open HJ.TensorCubic (family family_cost family_freq lower lower_pos N N_pos base frequencies Triple)
open scoped InnerProductSpace

variable (e : Catalog) (c t : ℝ)

theorem transition_bound (W : Ordered e → ℂ) (s : Finset Site) (g : Ordered e)
    (hg : g.val.support ⊆ s) :
    ‖transition e c t W g‖ ≤ ‖response e c t W s‖ := by
  classical
  let z := ∑ h ∈ cutoff e s, Burst.term e c t (transition e c t W) h
  have he : ⟪g.val.excited e c t,z⟫_ℂ = transition e c t W g := by
    unfold z
    rw [inner_sum,sum_eq_single_of_mem g (mem_cutoff.mpr hg),
      Burst.inner_positive,if_pos rfl]
    intro h _ hh
    rw [Burst.inner_positive,if_neg hh.symm]
  have r := norm_inner_le_norm (𝕜 := ℂ) (g.val.excited e c t) z
  rw [he,g.val.unit,one_mul] at r
  rw [response_eq]
  exact r

theorem orient_norm (g : Triad) :
    ‖transition e c t 1 (Burst.orient e g)‖ = ‖(V g:ℂ)‖ * ‖g.amplitude₃ c t‖ := by
  have swapV : V (Burst.swap g) = V g := by
    simp only [V,Burst.swap,vertex]
    ring
  rw [transition,Pi.one_apply,one_mul,norm_mul,Burst.orient]
  split
  · rfl
  · change ‖(V (Burst.swap g):ℂ)‖ * ‖(Burst.swap g).amplitude₃ c t‖ = _
    rw [swapV]
    simp only [Triad.amplitude₃_norm,Burst.swap,mul_comm (sd c (siteK g.b) t)
      (sd c (siteK g.a) t)]

theorem sd_lower (x : Site) :
    1 ≤ sd c (siteK x) t ^ 2 * (siteK x * size c t ^ 2) := by
  have hk := siteK_pos x
  have ha := size_pos c t
  rw [sd,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem amp_lower (g : Triad) :
    2 ≤ ‖g.amplitude₃ c t‖^2 * ((frequencies g).prod * size c t ^ 6) := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (sd_lower c t g.a) (sd_lower c t g.b)) (sd_lower c t g.d)
  rw [Triad.amplitude₃_norm,mul_pow,Real.sq_sqrt (by norm_num),frequencies,Triple.prod]
  dsimp only
  linarith only [h]

/-- A single circular coefficient grows at least as the square root
of the integer dilation, uniformly in every larger site cutoff. -/
theorem instant_lower (n : ℕ) (s : Finset Site) (hs : (family n).support ⊆ s) :
    lower * N n ≤ 30 * size c t ^ 6 * ‖response e c t 1 s‖^2 := by
  have hv := (le_div_iff₀ (pow_pos (N_pos n) 4)).mp (family_cost n)
  have ha := amp_lower c t (family n)
  rw [family_freq,Triple.dilate_prod,show base.prod = 60 by norm_num [base,Triple.prod]] at ha
  have h := mul_le_mul hv ha (by norm_num) (sq_nonneg _)
  have h₀ := transition_bound e c t 1 s (Burst.orient e (family n)) (by rwa [orient_support])
  rw [orient_norm] at h₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h₀ 2) (by positivity))
  apply (mul_le_mul_iff_left₀ (show 0 < 2*N n^3 from mul_pos (by norm_num) (pow_pos (N_pos n) _))).mp
  linarith only [h]

theorem instant_diverges :
    Tendsto (fun s : Finset Site => ‖response e c t 1 s‖) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (30 * size c t ^ 6 * b^2 / lower)
  have h := (div_lt_iff₀ lower_pos).mp hn
  have h' : 30 * size c t ^ 6 * b^2 < lower * N n := by
    rw [N]
    linarith only [h,lower_pos]
  filter_upwards [eventually_ge_atTop (family n).support] with s hs
  have h'' := h'.trans_le (instant_lower e c t n s hs)
  have ha := size_pos c t
  exact le_of_sq_le_sq (le_of_lt ((mul_lt_mul_iff_right₀
    (show 0 < 30 * size c t ^ 6 by positivity)).mp h'')) (norm_nonneg _)

#print axioms transition_bound
#print axioms instant_lower
#print axioms instant_diverges
end Collinear
end ADM.Quantum.EinsteinVertex
