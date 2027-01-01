import TorusCanonicalSuccessiveBase
/-! # Branch-vector estimates and joint laws -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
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
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}


section Bound
variable {ι : Type} [Fintype ι] {r z : ℝ} {x y v : ι → ↥neutral}

theorem triangle (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h₁ : ∑ i, ‖x i - y i‖^2 ≤ r^2) (h₂ : ∑ i, ‖y i - v i‖^2 ≤ z^2) :
    ∑ i, ‖x i - v i‖^2 ≤ (r+z)^2 := by
  let e := (Fintype.equivFin ι).symm
  have hh := Pair.Sequence.minkowski (f:=fun i => x (e i)-y (e i))
    (g:=fun i => y (e i)-v (e i)) hr hz
    ((e.sum_comp (fun i => ‖x i - y i‖^2)).le.trans h₁)
    ((e.sum_comp (fun i => ‖y i - v i‖^2)).le.trans h₂)
  simp only [sub_add_sub_cancel] at hh
  exact (e.sum_comp (fun i => ‖x i - v i‖^2)).symm.le.trans hh

theorem variation (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1) (hr : 0 ≤ r)
    (he : ∑ i, ‖x i - y i‖^2 ≤ r^2) :
    ∑ i, |‖x i‖^2 - ‖y i‖^2| ≤ 2*r := by
  have oneSide {v : ι → ↥neutral} (hv : ∑ i, ‖v i‖^2 = 1) :
      ∑ i, ‖x i-y i‖ * ‖v i‖ ≤ r := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖x i-y i‖) (fun i => ‖v i‖)).trans ?_
    rw [hv,Real.sqrt_one,mul_one]
    exact Real.sqrt_le_iff.mpr ⟨hr,he⟩
  rw [two_mul]
  refine le_trans ?_ (add_le_add (oneSide hx) (oneSide hy))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    ← mul_add]
  nlinarith only [mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (x i) (y i))
    (add_nonneg (norm_nonneg (x i)) (norm_nonneg (y i)))]

end Bound

#print axioms triangle
#print axioms variation

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
