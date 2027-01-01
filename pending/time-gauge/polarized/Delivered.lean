import Recovered
import Curvature
import Readoff

/- **One spacetime out of one family of states.** This file puts the results on the state with many waves together. The state fixes two functions `H` and `γ` of the time and the distance from the axis: `H` by the least mean values of `Readoff`, and `γ` by the determinants of `Recovered`. There is exactly one such pair. The metric made of them solves Einstein's equations for empty space in four dimensions. -/
namespace Delivered
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Weber Crossed Coherent Words Reversed Large Firm Weighed Fleet Least Pulses Offaxis Determinants Clockrate Curvature
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- The least mean value over all trials in the state with the scale `c`, for the vector `v` at the event with the distance `c ρ` and the time `c τ`. -/
noncomputable def leastMean {r : ℝ} (hr : 1 / 2 < r) (L : List (ℂ × ℝ)) (ρ τ : ℝ) (v : Bool → ℂ) (c : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ q, Trial q v ∧ s = (⟪into (crest (waves c L)), lengths hr c (fun _ : Fin 1 => q) (fun _ => (ρ, τ)) [0] (crest (waves c L))⟫_ℂ / ((‖slide (ahead r (by linarith)) (crest (waves c L))‖ ^ 2 : ℝ) : ℂ)).re}

/-- The determinant with `2N` rows acts on the state at large scales like the number `d`, times the damping. -/
def Shown {r : ℝ} (hr : 1 / 2 < r) (L : List (ℂ × ℝ)) (ρ τ : ℝ) (N : ℕ) (d : ℝ) : Prop := ∀ ord : List (Fin (N + N)), ord.Nodup → (∀ i, i ∈ ord) →
  Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖determinant hr c (mode N) (ρ, τ) ord (crest (waves c L)) - ((d : ℂ) * (Real.exp (-(2 * r * (N + N : ℕ) * Fleet.energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0)

/-- **The state shows the functions `H` and `γ`.** The least mean values give the lengths `e^H` and `e^{-H}`, and the determinants give `e^{2γ}`. On the axis `γ` is zero. -/
structure Shows {r : ℝ} (hr : 1 / 2 < r) (L : List (ℂ × ℝ)) (H γ : ℝ → ℝ → ℝ) : Prop where
  lengths : ∀ τ ρ v, Tendsto (leastMean hr L ρ τ v) atTop (𝓝 (‖v false‖ ^ 2 * Real.exp (H τ ρ) + ‖v true‖ ^ 2 * Real.exp (-H τ ρ)))
  clocks : ∀ τ ρ, ρ ≠ 0 → ∃ d : ℕ → ℝ, (∀ N, Shown hr L ρ τ N (d N)) ∧ Tendsto d atTop (𝓝 (Real.exp (2 * γ τ ρ)))
  axis : ∀ τ, γ τ 0 = 0

variable {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r)

/-- The number is fixed by the state. -/
theorem acts_one {ρ τ : ℝ} {N : ℕ} {d d' : ℝ} (h : Shown hr L ρ τ N d) (h' : Shown hr L ρ τ N d') : d = d' := by
  have a := h (List.finRange (N + N)) (List.nodup_finRange _) (fun i => List.mem_finRange i)
  have b := h' (List.finRange (N + N)) (List.nodup_finRange _) (fun i => List.mem_finRange i)
  let e := Real.exp (-(2 * r * (N + N : ℕ) * Fleet.energy L))
  have e0 : 0 < e := Real.exp_pos _
  have s := a.add b
  rw [add_zero] at s
  have c : Tendsto (fun _ : ℝ => |d - d'| * e) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun c => ?_) s
    have n := crest_ne (waves c L)
    rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ n]
    have k : ‖(((d : ℂ) * (e : ℂ)) - ((d' : ℂ) * (e : ℂ))) • into (crest (waves c L))‖ = |d - d'| * e * ‖crest (waves c L)‖ := by
      rw [norm_smul, LinearIsometry.norm_map, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg e0.le]
    rw [← k, sub_smul]
    set D := determinant hr c (mode N) (ρ, τ) (List.finRange (N + N)) (crest (waves c L))
    have t := norm_sub_le_norm_sub_add_norm_sub (((d : ℂ) * (e : ℂ)) • into (crest (waves c L))) D (((d' : ℂ) * (e : ℂ)) • into (crest (waves c L)))
    rwa [norm_sub_rev _ D] at t
  have z := tendsto_nhds_unique c tendsto_const_nhds
  have z' : |d - d'| = 0 := (mul_eq_zero.mp z.symm).resolve_right e0.ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp z')

include ξ0 hL

theorem shows : Shows hr L (fun τ ρ => height L ρ τ) (fun τ ρ => gamma L ρ τ) where
  lengths τ ρ v := Readoff.read_off ξ0 hL hr (ρ, τ) v
  clocks τ ρ h := by
    obtain ⟨d, -, t, a⟩ := Recovered.clock_rate ξ0 hL hr (ρ, τ) h
    exact ⟨d, fun N ord nd full => a N ord nd full, t⟩
  axis τ := gamma_axis L τ

omit ξ0 hL in
theorem shows_one {H γ H' γ' : ℝ → ℝ → ℝ} (h : Shows hr L H γ) (h' : Shows hr L H' γ') : H = H' ∧ γ = γ' := by
  refine ⟨funext fun τ => funext fun ρ => ?_, funext fun τ => funext fun ρ => ?_⟩
  · have u := tendsto_nhds_unique (h.lengths τ ρ fun b => if b then 0 else 1) (h'.lengths τ ρ fun b => if b then 0 else 1)
    simpa using u
  · by_cases z : ρ = 0
    · rw [z, h.axis, h'.axis]
    · obtain ⟨d, a, t⟩ := h.clocks τ ρ z
      obtain ⟨d', a', t'⟩ := h'.clocks τ ρ z
      have e : d = d' := funext fun N => acts_one hr (a N) (a' N)
      subst e
      have := Real.exp_injective (tendsto_nhds_unique t t')
      linarith

/-- **One spacetime.** The states with many waves fix exactly one pair of functions `H` and `γ`. The metric `e^H (e^γ (-dτ² + dρ²) + ρ² dφ²) + e^{-H} dz²` with these functions solves Einstein's equations for empty space, and far away `γ` is twice the energy. -/
theorem one_spacetime : ∃ g : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ), Shows hr L g.1 g.2 ∧ (∀ g', Shows hr L g'.1 g'.2 → g' = g) ∧
    (∀ j k x, 0 < x 1 → ricci (metric g.1 g.2) j k x = 0) ∧ ∀ τ, Tendsto (g.2 τ) atTop (𝓝 (2 * Fleet.energy L)) := by
  have hL' : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1
  have s := shows ξ0 hL hr
  refine ⟨(_, _), s, fun g' h => ?_, fun j k x hx => pulse_empty hL' j k x hx, fun τ => gamma_far hL' τ⟩
  have o := shows_one hr h s
  exact Prod.ext o.1 o.2

#print axioms acts_one
#print axioms shows
#print axioms shows_one
#print axioms one_spacetime
end Delivered
