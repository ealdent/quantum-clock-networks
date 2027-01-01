import TorusCanonicalTomographyLaw
import TorusCanonicalOneSystem

/-! # Finite orthogonal pairs in the neutral physical space -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
/-- The normalized component of y perpendicular to a unit x. -/
def rest (x y : ↥neutral) := y - ⟪x,y⟫_ℂ • x
def normalRest (x y : ↥neutral) := ((‖rest x y‖:ℂ)⁻¹) • rest x y

theorem rest_exact {x y : ↥neutral} (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) :
    normalRest x y = y := by
  simp [normalRest,rest,ho,hy]

theorem rest_valid {x y : ↥neutral} (hx : ‖x‖ = 1) (hp : 0 < ‖rest x y‖) :
    ‖normalRest x y‖ = 1 ∧ ⟪x,normalRest x y⟫_ℂ = 0 := by
  constructor
  · rw [normalRest,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  rw [normalRest,inner_smul_right,rest,inner_sub_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hx]
  simp

theorem finite_pair {x y : ↥neutral} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪x,y⟫_ℂ = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ e ∈ particles, ∃ f ∈ particles, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e,f⟫_ℂ = 0 ∧
      ‖x-e‖ < ε ∧ ‖y-f‖ < ε := by
  choose e hmem hn herr using fun n : ℕ =>
    normalize_near hx (show 0 < 1 / ((n:ℝ)+1) by positivity)
  choose f hf _ hfr using fun n : ℕ =>
    normalize_near hy (show 0 < 1 / ((n:ℝ)+1) by positivity)
  have approx {v : ℕ → ↥neutral} {z : ↥neutral}
      (h : ∀ n, ‖z-v n‖ < 1 / ((n:ℝ)+1)) : Tendsto v atTop (𝓝 z) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) ?_)
    exact fun i => by rw [norm_sub_rev]; exact (h i).le
  have hx' := approx herr
  have hy' := approx hfr
  have hr : Tendsto (fun n => rest (e n) (f n)) atTop (𝓝 y) := by
    simpa [rest,ho] using hy'.sub ((hx'.inner (𝕜 := ℂ) hy').smul hx')
  have hv : Tendsto (fun n => normalRest (e n) (f n)) atTop (𝓝 y) := by
    have hl := (hr.norm.ofReal.inv₀ (by simp [hy])).smul hr
    simpa [hy,normalRest] using hl
  obtain ⟨k,hk,hu,hv'⟩ := ((hr.norm.eventually (lt_mem_nhds (by rw [hy]; norm_num : 0 < ‖y‖))).and
    ((Metric.tendsto_nhds.mp hx' ε he).and (Metric.tendsto_nhds.mp hv ε he))).exists
  obtain ⟨h₁,h₂⟩ := rest_valid (hn k) hk
  rw [dist_comm,dist_eq_norm] at hu hv'
  exact ⟨e k,hmem k,_,particles.smul_mem _ (particles.sub_mem (hf k)
    (particles.smul_mem _ (hmem k))),hn k,h₁,h₂,hu,hv'⟩

#print axioms rest_exact
#print axioms rest_valid
#print axioms finite_pair

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
