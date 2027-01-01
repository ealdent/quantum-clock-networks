import Proper
import Delivered

/- **Two kinds of states with a definite geometry.** One is the state with both polarizations, which depends on two numbers. The other one is the state of many waves of one kind. It can have any finite number of pulses, each with its own strength, width and instant. So these spacetimes form a family without a bound on the number of parameters. For both kinds the rate of the clocks is the one of a metric that solves Einstein's equations. -/
namespace Definite
open Swaps Mirror Weave Entries Glide Evolve Faithful Firm Large Offaxis Determinants Regained Adjoined Clocks Proper Weber Pulses Clockrate
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

section turned
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)
include α0 ν0

/-- **The states with both polarizations.** -/
theorem turned_known : Known (states α ν) (Rated.axial α ν) (Priced.worth α ν) (Entire.height α ν) fun τ ρ => Tempo.tempo α ν ρ τ where
  there := states_ne α0 ν0
  real _ _ _ := Complex.conj_ofReal _
  energy := by
    have e := (shows α0 ν0 (b := 1) (by norm_num)).energy 1 zero_le_one
    rwa [one_mul] at e
  determinants hb _ hx _ hq _ nd full := IsLittleO.of_norm_right (g' := states α ν) (Rated.turned_determinant α0 ν0 hb _ hx hq nd full 0)
  small ρ0 τ := Lumped.rate_limit α0 ν0 ρ0 τ
  large ρ0 τ := Corner.corner_limit α0 ν0 ρ0 τ
  smooth ρ0 := (continuous_iff_continuousAt.mpr fun t => (Entire.height_two α0 ν0 t _ ρ0).1.continuousAt).add (continuous_iff_continuousAt.mpr fun t => (Tempo.tempo_two α0 ν0 t _ ρ0).1.continuousAt)

omit α0 ν0 in
/-- The rate is `√(-g₀₀)` in the spacetime with both polarizations. -/
theorem turned_rate (ρ t : ℝ) : √(-Entire.spacetime α ν ![t, ρ, 0, 0] 0 0) = swift (Entire.height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) ρ t := by
  have e : -Entire.spacetime α ν ![t, ρ, 0, 0] 0 0 = Real.exp (Entire.height α ν t ρ + Tempo.tempo α ν ρ t) := by
    rw [Real.exp_add]
    show -(-(Real.exp (Entire.height α ν t ρ) * Real.exp (Tempo.tempo α ν ρ t))) = _
    ring
  rw [e, swift, ← Real.exp_half]

omit α0 ν0 in
/-- So the proper time is the one of this spacetime. -/
theorem turned_proper (ρ T : ℝ) : proper (Entire.height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) ρ T = ∫ t in (0 : ℝ)..T, √(-Entire.spacetime α ν ![t, ρ, 0, 0] 0 0) := by simp only [proper, turned_rate]
end turned

section pulses
/-- The states with the pulses of the list `L`. -/
noncomputable def train (L : List (ℂ × ℝ)) (c : ℝ) : Waves := Fleet.many L c 0

/-- The functions `H` and `γ` of the pulses. -/
noncomputable def tall (L : List (ℂ × ℝ)) (τ ρ : ℝ) : ℝ := height L ρ τ
noncomputable def quick (L : List (ℂ × ℝ)) (τ ρ : ℝ) : ℝ := gamma L ρ τ

variable {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2)
include ξ0 hL

theorem positive : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1

/-- **The states with any number of pulses.** -/
theorem train_known : Known (train L) (shaped (Fleet.tones L)) (Fleet.energy L) (tall L) (quick L) := by
  have pos := positive ξ0 hL
  have small : ∀ ρ τ, Tendsto (fun N => classical (shaped (Fleet.tones L)) (mode N) (ρ, τ)) atTop (𝓝 (Real.exp (2 * gamma L ρ τ) : ℂ)) := fun ρ τ =>
    ((Complex.continuous_ofReal.tendsto _).comp (Recovered.rises_to pos ρ τ).2).congr fun N => (Recovered.classical_mode pos ρ τ N).symm
  refine ⟨?_, fun a b τ => ?_, ?_, fun {n b} hb {x} hx {q} hq {ord} nd full => ?_, fun _ τ => small _ τ, fun {ρ} _ τ => ?_, fun {ρ} _ => ?_⟩
  · filter_upwards [(Fleet.many_solid ξ0 hL).there] with c hc using norm_pos_iff.mp hc
  · rw [Fleet.shaped_tones]
    by_cases h : a = b
    · rw [if_pos h]
      exact Complex.conj_ofReal _
    · rw [if_neg h]
      exact map_zero _
  · have e := Rated.into_damp (Fleet.damp_number ξ0 hL 0 zero_le_one) 1
    refine IsLittleO.of_norm_right (g' := train L) (e.congr' ?_ .rfl)
    filter_upwards [(Fleet.many_solid ξ0 hL).slid 0 zero_le_one] with c hc
    rw [one_smul, one_mul, ← hc, one_mul]
    rfl
  · have u := Rated.determinant_sharp (Fleet.many_solid ξ0 hL) hb (Fleet.tones_continuous ξ0 hL) (Fleet.tones_bounded ξ0 hL) x hx hq nd full 0
    have w := Rated.into_damp (Fleet.damp_number ξ0 hL 0 (k := 2 * b * n) (by positivity)) (classical (shaped (Fleet.tones L)) q x)
    exact IsLittleO.of_norm_right (g' := train L) ((u.add w).congr_left fun c => by simp only [train]; abel)
  · have l := least_height ρ τ pos (Corner.lone 0)
    have s : ‖Corner.lone 0 false‖ ^ 2 * Real.exp (height L ρ τ) + ‖Corner.lone 0 true‖ ^ 2 * Real.exp (-height L ρ τ) = Real.exp (tall L τ ρ) := by simp [Corner.lone, tall]
    rw [s] at l
    exact Corner.corner_from (Fleet.tones_continuous ξ0 hL) ρ τ (Fleet.tones_bounded ξ0 hL) (H := tall L τ ρ) (G := quick L τ ρ) (small ρ τ) l
  · exact (continuous_iff_continuousAt.mpr fun t => (height_time pos ρ t).continuousAt).add (continuous_iff_continuousAt.mpr fun t => (gamma_time pos ρ t).continuousAt)

omit ξ0 hL in
/-- The rate is `√(-g₀₀)` in the spacetime of the pulses. -/
theorem train_rate (H γ : ℝ → ℝ → ℝ) (ρ t : ℝ) : √(-Curvature.metric H γ ![t, ρ, 0, 0] 0 0) = swift H γ ρ t := by
  have e : -Curvature.metric H γ ![t, ρ, 0, 0] 0 0 = Real.exp (H t ρ + γ t ρ) := by
    simp [Curvature.metric]
  rw [e, swift, ← Real.exp_half]

omit ξ0 hL in
/-- So the proper time is the one of this spacetime. -/
theorem train_proper (H γ : ℝ → ℝ → ℝ) (ρ T : ℝ) : proper H γ ρ T = ∫ t in (0 : ℝ)..T, √(-Curvature.metric H γ ![t, ρ, 0, 0] 0 0) := by simp only [proper, train_rate]
end pulses

#print axioms turned_known
#print axioms turned_rate
#print axioms turned_proper
#print axioms positive
#print axioms train_known
#print axioms train_rate
#print axioms train_proper
end Definite
