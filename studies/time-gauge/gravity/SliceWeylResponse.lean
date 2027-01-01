import SliceWeylWitness

/-! # A quantitative response at timelike separation. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}

def oscillation (p : Profile δ) (u : Slot) (t : ℝ) :=
  ∑' k, pair p u u k * Real.sin (omega k*t)

def gradient (p : Profile δ) (u : Slot) (t : ℝ) :=
  ∑' k, pair p u u k * (Real.cos (omega k*t) * omega k)

theorem grad_sum (p : Profile δ) (u : Slot) :
    Summable (fun k => pair p u u k * omega k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pair_nonneg _ _ _) (energy_nonneg _))
    (fun k => ?_) ((area_four p).mul_left 2)
  exact (mul_le_mul_of_nonneg_right (pair_le p u k) (energy_nonneg k)).trans_eq
    (by unfold weight; ring)

theorem osc_sum (p : Profile δ) (u : Slot) (t : ℝ) :
    Summable (fun k => pair p u u k * Real.sin (omega k*t)) := by
  refine Summable.of_norm_bounded (pair_sum p u) fun k => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pair_nonneg p u k)]
  exact mul_le_of_le_one_right (pair_nonneg p u k) (Real.abs_sin_le_one _)

theorem gradient_pos (p : Profile δ) (u : Slot) :
    p.a 1 / 2 ≤ gradient p u 0 := by
  obtain ⟨k,hk,hp⟩ := witness p u
  simp only [gradient,mul_zero,Real.cos_zero,one_mul]
  simpa only [hk,hp,mul_one] using (grad_sum p u).le_tsum k
    (fun j _ => mul_nonneg (pair_nonneg _ _ _) (energy_nonneg _))

theorem osc_diff (p : Profile δ) (u : Slot) (t : ℝ) :
    HasDerivAt (oscillation p u) (gradient p u t) t := by
  refine hasDerivAt_tsum
    (g:=fun (k : Momentum) (y : ℝ) => pair p u u k * Real.sin (omega k*y))
    (g':=fun k y => pair p u u k * (Real.cos (omega k*y) * omega k))
    (y₀:=0) (grad_sum p u) ?_ ?_ (osc_sum p u 0) t
  · intro k y
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul (omega k)).sin.const_mul
      (pair p u u k))
  · intro k y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pair_nonneg p u k),abs_mul,
      abs_of_nonneg (energy_nonneg k)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (energy_nonneg k)
      (Real.abs_cos_le_one _)) (pair_nonneg p u k)

theorem osc_lower (p : Profile δ) (u : Slot) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, p.a 1 / 4 < oscillation p u t / t := by
  have ht := (osc_diff p u 0).tendsto_slope_zero
  have lo : p.a 1 / 4 < gradient p u 0 := lt_of_lt_of_le
    (by linarith [p.one]) (gradient_pos p u)
  simpa [oscillation,div_eq_inv_mul] using ht.eventually (lt_mem_nhds lo)
theorem pair_self_neg (p : Profile δ) (u : Slot) (k : Momentum) :
    pair p u u (-k) = pair p u u k := by
  cases u
  · exact pair_EE_neg _ _ _ _ _ _
  · rw [pair_BB,pair_BB,pair_EE_neg]

theorem kernel_self (p : Profile δ) (u : Slot) (t : ℝ) (k : Momentum) :
    kernel p u u t 0 k =
      2 * Complex.I * ((pair p u u k * Real.sin (omega k*t) : ℝ):ℂ) := by
  have key (s : ℝ) : phase s - phase (-s) = 2 * (Real.sin s:ℂ) * Complex.I := by
    simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  rw [kernel_eq,pair_self_neg,← mul_sub,key,Complex.ofReal_mul]
  simp [angle,show phase 0 = 1 by simp [phase]]
  ring

theorem kernel_coincident (p : Profile δ) (u : Slot) (t : ℝ) :
    ∑' k, kernel p u u t 0 k = 2 * Complex.I * (oscillation p u t:ℂ) := by
  simp only [kernel_self,tsum_mul_left,oscillation,Complex.ofReal_tsum]

theorem kernel_near (p : Profile δ) (u : Slot) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' k, kernel p u u t 0 k ≠ 0 := by
  filter_upwards [osc_lower p u] with t hl
  rw [kernel_coincident]
  have hn : oscillation p u t ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hl
    linarith [p.one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hn)

#print axioms grad_sum
#print axioms osc_sum
#print axioms gradient_pos
#print axioms osc_diff
#print axioms osc_lower
#print axioms pair_self_neg
#print axioms kernel_self
#print axioms kernel_coincident
#print axioms kernel_near

end Tidal

end ADM.Slice
