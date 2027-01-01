import TorusCanonicalAutonomousVelocity
import TorusCanonicalAutonomousSteps
import TorusCanonicalAutonomousBudget
/-! # Resource lower bound on the very same triggered display -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable (R : Protocol P L Y) (h : ℝ) (k : ℕ)
open scoped Classical

def busyChance (ξ : Console R h k) :=
  (⟪ξ,mask (display R h k) none ξ⟫_ℂ).re

private theorem unread (j : Step k) (x : Bank (cells R h k j)) :
    (∑ i, @ite ℝ (tag R h k j i = none) (Classical.propDecidable _) (‖x i‖^2) 0) =
    if j = .inr () then 0 else ‖x‖^2 := by
  rcases j with j|⟨⟩
  · simp only [tag,if_true,←PiLp.norm_sq_eq_of_L2,reduceCtorEq,if_false]
  simp [tag]

theorem busyChance_eq (ξ : Console R h k) :
    busyChance R h k ξ = ∑ S : Face (bits k), if height k ≤ S.card then 0 else ‖ξ S‖^2 := by
  rw [busyChance,mask_born]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (unread R h k (layer k S.card) (ξ S)).trans ?_
  simp only [at_end]

theorem busyChance_lower (ξ : Console R h k) (hu : ‖ξ‖ = 1) :
    (height k : ℝ) * (1 - busyChance R h k ξ) ≤
      (⟪ξ, counter (chip R h k) Finset.card ξ⟫_ℂ).re := by
  have hn : (1:ℝ) = ∑ S, ‖ξ S‖^2 := by rw [←PiLp.norm_sq_eq_of_L2,hu,one_pow]
  rw [busyChance_eq,hn,← Finset.sum_sub_distrib,Finset.mul_sum,counted]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · next hs =>
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sq_nonneg _)
  rw [sub_self,mul_zero]
  positivity

theorem count_blank (x : System) :
    counter (chip R h k) Finset.card (blank R h k x) = 0 := by
  refine PiLp.ext fun S => ?_
  rw [counter_at]
  by_cases he : S = ∅
  · subst S; rw [Finset.card_empty,Nat.cast_zero,zero_smul]; rfl
  rw [blank,PiLp.toLp_apply,if_neg he,smul_zero]
  rfl

/-- Any bounded serial Hamiltonian G/2, even with an arbitrary scalar removed,
has to pay this bandwidth times elapsed-time cost when starting blank.
The right side refers to the actual generator in our units. -/
theorem necessary (G : Console R h k →L[ℂ] Console R h k)
    (hg : Serial Finset.card G) (hc : IsSelfAdjoint G)
    (x : System) (hx : ‖blank R h k x‖ = 1) (τ e₀ : ℝ) :
    (height k : ℝ) * (1 - busyChance R h k (bend G hc τ (blank R h k x))) ≤
      ‖G - (e₀:ℂ) • 1‖ / 2 * |τ| := by
  have hb := hg.travel hc _ hx τ e₀
  rw [count_blank,inner_zero_right,Complex.zero_re,sub_zero] at hb
  exact (busyChance_lower R h k _ (by rw [LinearIsometryEquiv.norm_map,hx])).trans hb

#print axioms busyChance_eq
#print axioms busyChance_lower
#print axioms count_blank
#print axioms necessary

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
