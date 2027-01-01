import TorusCanonicalModeGram

/-! # The same finite encoder preserves every inner product -/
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
/-- Finite occupation, exact normalization of every superposition, and
    a bound known before the two amplitudes are supplied. -/
structure Frame2 (x y : ↥neutral) (m : ℕ) where
  e : ↥neutral
  f : ↥neutral
  es : e ∈ particles
  fs : f ∈ particles
  en : ‖e‖ = 1
  fn : ‖f‖ = 1
  orth : ⟪e,f⟫_ℂ = 0
  first : ‖x-e‖ < 1 / ((m:ℝ)+1)
  second : ‖y-f‖ < 1 / ((m:ℝ)+1)

variable {x y : ↥neutral} {m : ℕ} (V : Frame2 x y m)

def Frame2.send (u : ℂ × ℂ) := u.1 • V.e + u.2 • V.f

theorem Frame2.sparse (u : ℂ × ℂ) : V.send u ∈ particles :=
  particles.add_mem (particles.smul_mem _ V.es) (particles.smul_mem _ V.fs)

theorem Frame2.pairing (u v : ℂ × ℂ) :
    ⟪V.send u,V.send v⟫_ℂ = conj u.1 * v.1 + conj u.2 * v.2 := by
  have hr : ⟪V.f,V.e⟫_ℂ = 0 := by rw [← inner_conj_symm,V.orth,map_zero]
  simp [Frame2.send,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    V.orth,hr,inner_self_eq_norm_sq_to_K,V.en,V.fn,mul_comm]

theorem Frame2.unit {u : ℂ × ℂ} (hu : u ∈ amplitudes) : ‖V.send u‖ = 1 := by
  have hz : ⟪u.1 • V.e,u.2 • V.f⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,V.orth,mul_zero,mul_zero]
  have hs : ‖V.send u‖^2 = 1 := by
    rw [Frame2.send,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz,
      norm_smul,norm_smul,V.en,V.fn,mul_one,mul_one,← pow_two,← pow_two]
    exact hu
  nlinarith [norm_nonneg (V.send u)]

theorem Frame2.near {u : ℂ × ℂ} (hu : u ∈ amplitudes) :
    ‖(u.1 • x + u.2 • y) - V.send u‖ ≤ 2 / ((m:ℝ)+1) := by
  change ‖u.1‖^2 + ‖u.2‖^2 = 1 at hu
  have h₁ : ‖u.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖u.2‖]
  have h₂ : ‖u.2‖ ≤ 1 := by nlinarith [sq_nonneg ‖u.1‖]
  rw [Frame2.send,add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,show 2 / ((m:ℝ)+1) = 2 * (1 / ((m:ℝ)+1)) by ring]
  linarith only [mul_le_of_le_one_left (norm_nonneg (x-V.e)) h₁,
    mul_le_of_le_one_left (norm_nonneg (y-V.f)) h₂,V.first,V.second]

#print axioms Frame2.sparse
#print axioms Frame2.pairing
#print axioms Frame2.unit
#print axioms Frame2.near

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
