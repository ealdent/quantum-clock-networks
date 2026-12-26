import Formal.ClockCirculation

/-!
Two independently specified scales agree at leading order. The
one-ring winding flux in the shared state, times the elapsed phase
time per site, tends to one. This is a statement about mean current,
not the existence of trajectories.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Real Filter Topology
theorem dock_bounds :
    1/(1+n*baseRate n)^2 ≤ Circle.multiplicity n * dockWeight n^2 ∧
    Circle.multiplicity n * dockWeight n^2 ≤ 1 := by
  have p := base_pos (n:=n)
  have k := sum_le_sum (s:=univ) fun a _ =>
    pow_le_pow_left₀ (positive _ _).le (profile_bound (n:=n) _ p a) 2
  have h := sum_le_sum (s:=univ) fun a _ =>
    pow_le_pow_left₀ (positive _ _).le (at_least (n:=n) _ p a) 2
  rw [unit,sum_const,card_univ,nsmul_eq_mul,size,mul_pow] at k
  rw [unit (n:=n) (baseRate n),sum_const,card_univ,nsmul_eq_mul,size] at h
  refine ⟨?_,h⟩
  rw [div_le_iff₀ (by positivity),dockWeight]
  linarith

theorem winding_limit :
    Tendsto (fun n : ℕ => (n:ℝ) * sin (2*π/n)) atTop (𝓝 (2*π)) := by
  have x : Tendsto (fun n : ℕ => π / (n:ℝ)) atTop (𝓝 0) := by
    simpa [mul_one_div] using tendsto_one_div_atTop_nhds_zero_nat.const_mul π
  have h := (sine_limit.mul (Real.continuous_cos.continuousAt.tendsto.comp x)).const_mul 2
  rw [cos_zero,mul_one] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply]
  rw [mul_div_assoc,sin_two_mul]; ring

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
variable (growth : Tendsto N atTop atTop)
include growth

theorem dock_limit : Tendsto (fun k => (N k:ℝ)^2 * dockWeight (N k)^2) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div
    (((tendsto_const_nhds (x:=(1:ℝ))).add (correction_limit.comp growth)).pow 2) (by norm_num)
  norm_num at h
  have a : Tendsto (fun k => Circle.multiplicity (N k) * dockWeight (N k)^2) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun k => dock_bounds.1) (fun k => dock_bounds.2)
  have d := a.div (volume_limit.comp growth) (by norm_num)
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at d
  refine d.congr' (Eventually.of_forall fun k => ?_)
  have p := (multiplicity_pos (N k)).ne'
  simp only [Pi.div_apply,Function.comp_apply,div_div_eq_mul_div]
  field_simp

variable {Q : ℕ → ℕ} [∀ k, NeZero (Q k)]
variable (e : ∀ k, (N k : ZMod (Q k)) ≠ 0)
include e

theorem circulation_limit :
    Tendsto (fun k => (N k:ℝ)^3 * circulation (joint false (N k) (Q k))) atTop (𝓝 (4*π)) := by
  have h := (dock_limit growth).mul (winding_limit.comp growth)
  rw [show 2*(2*π) = 4*π by ring] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply]
  rw [flux_law false (e k),exponential,Complex.exp_ofReal_mul_I_im,one_val,Nat.cast_one,
    mul_one_div]
  ring

theorem calibration :
    Tendsto (fun k => step (N k) * circulation (joint false (N k) (Q k))) atTop (𝓝 1) := by
  have h := (step_limit growth).mul (circulation_limit growth e)
  rw [one_div,inv_mul_cancel₀ (by positivity)] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have p : (N k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N k)
  field_simp

end ClockNetwork.Resonance
