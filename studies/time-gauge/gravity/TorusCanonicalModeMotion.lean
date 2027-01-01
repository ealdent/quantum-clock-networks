import TorusCanonicalModeBudget

/-! # A local test for genuine dynamical change -/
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
set_option maxHeartbeats 360000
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
variable {u : ℂ × ℂ} {t : ℝ}

theorem density_changes (hc : c ≠ 0)
    (ht : |t| < a) (hco : coherence u ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[≠] t, |r| < a ∧ matrixOf (densityAt 1 s c r u) 0 1 ≠ matrixOf (densityAt 1 s c t u) 0 1 := by
  have hr : speed s c * Real.exp (-t) ≠ 0 := by
    unfold speed
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hc)
      (Real.exp_pos _).ne') (Real.exp_pos _).ne'
  have hd := (((epoch_slope s t hc).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (coherence u)
  have hn := hd.tendsto_nhdsNE
    (mul_ne_zero hco (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)))
  have ha : ∀ᶠ r in 𝓝[≠] t, |r| < a :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ha,hn.eventually self_mem_nhdsWithin] with r h₁ h₂
  refine ⟨h₁,?_⟩
  simp only [matrixOf,densityAt,Matrix.of_apply,if_true,if_neg (by decide : (1:Fin 2) ≠ 0),one_mul]
  exact h₂

theorem change_near (hc : c ≠ 0) (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (ht : |t| < a) (hco : coherence u ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[≠] t, |r| < a ∧ inferred R β u r 0 1 ≠ inferred R β u t 0 1 := by
  filter_upwards [density_changes (s:=s) hc ht hco] with r hr
  rw [inferred_eq R hm hu ht,inferred_eq R hm hu hr.1]
  exact hr

theorem fixed_iff (hc : c ≠ 0) (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (ht : |t| < a) :
    (∀ᶠ r : ℝ in 𝓝 t, inferred R β u r = inferred R β u t) ↔ u.1 = 0 ∨ u.2 = 0 := by
  have he : coherence u = 0 ↔ u.1 = 0 ∨ u.2 = 0 := by simp [coherence,or_comm]
  rw [← he]
  constructor
  · intro h
    by_contra hz
    obtain ⟨r,⟨-,hn⟩,hr⟩ := ((change_near R hc hm hu ht hz).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn (by rw [hr])
  intro hz
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with r hr
  rw [inferred_eq R hm hu (show |r| < a from hr),inferred_eq R hm hu ht]
  simp [densityAt,hz]

#print axioms density_changes
#print axioms change_near
#print axioms fixed_iff

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
