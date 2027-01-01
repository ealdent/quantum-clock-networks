import SliceRestartCylinder

/-! # Pullback to a variable reference slice, with uniform bounds for smooth cylinder tests -/
noncomputable section
namespace ADM.Slice.Restart
open Quantum Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (turn Invariant)
open AntiWick.Infinite (neutral AllMode End embed vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized vacuum_localized)
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Motion (Launch WaveBounds label)
open Motion.Readout (meter speed speed_pos)
open Osgood (Detector Probe BddTwo expect expect_centered expect_le atPlanck atPlanck_pos
  atPlanck_width atPlanck_limit unitFrame classicalRate fullBracket classicalRate_bound
  fullBracket_joint physical_bracket shearDetector_lifts shearProbe_smooth shearX)
open Sharp.Free (path)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a T p ε η δ h r t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {j : Fin 5} {γ : ℝ → TorusAtlas.State} {α : Labels} {ψ : ℝ → ↥neutral}
open TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

/-- One interval and one threshold, including both time orderings. -/
def Near (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ D → |t| ≤ D → P h r t

namespace Near
variable {P Q : ℝ → ℝ → ℝ → Prop}
theorem mono (hp : Near P) (he : ∀ h r t, P h r t → Q h r t) : Near Q := by
  obtain ⟨D,hd,h⟩ := hp
  refine ⟨D,hd,?_⟩
  filter_upwards [h] with h he' r t hr ht using he _ _ _ (he' r t hr ht)

theorem and (hp : Near P) (hq : Near Q) : Near (fun h r t => P h r t ∧ Q h r t) := by
  obtain ⟨D,hd,h⟩ := hp
  obtain ⟨D',hd',h'⟩ := hq
  refine ⟨min D D',lt_min hd hd',?_⟩
  filter_upwards [h,h'] with h hp' hq' r t hr ht
  exact ⟨hp' r t (le_min_iff.mp hr).1 (le_min_iff.mp ht).1,
    hq' r t (le_min_iff.mp hr).2 (le_min_iff.mp ht).2⟩

theorem planck {q : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, q x) :
    Near (fun h _ _ => q h) := ⟨1,zero_lt_one,h.mono fun _ hh _ _ _ _ => hh⟩

theorem time {D : ℝ} (hd : 0 < D) : Near (fun _ _ t => |t| ≤ D) :=
  ⟨D,hd,Eventually.of_forall fun _ _ _ _ ht => ht⟩
end Near

section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The physical operator at t pulled back only as far as the chosen slice r. -/
def atSlice (A : Path E) (h r t : ℝ) (Y : E →L[ℂ] E) :=
  A.U h⁻¹ t r * Y * A.U h⁻¹ r t

theorem view_atSlice (A : Path E) (h r t : ℝ) (Y : E →L[ℂ] E) :
    view A h (atSlice A h r t Y) r = view A h Y t := by
  simp only [atSlice,view,mul_assoc]
  rw [A.U_mul,← mul_assoc,A.U_mul]

theorem expect_atSlice (A : Path E) (h r t : ℝ) (Y : E →L[ℂ] E) (x : E) :
    expect (atSlice A h r t Y) x = expect Y (A.U h⁻¹ r t x) := by
  have hi := (A.evolve h⁻¹ r t).inner_map_map x (atSlice A h r t Y x)
  rw [Path.evolve_apply,Path.evolve_apply,atSlice,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,A.U_inverse] at hi
  exact congrArg Complex.re hi.symm

theorem expect_initial (A : Path E) (h r t : ℝ) (Y : E →L[ℂ] E) (x : E) :
    expect (view A h Y t) (A.U h⁻¹ r 0 x) = expect (atSlice A h r t Y) x := by
  rw [← view_atSlice A h r t Y,view]
  change expect (atSlice A h 0 r _) _ = _
  rw [expect_atSlice,A.U_inverse]

theorem atSlice_drift (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) {M : ℝ}
    (hv : ∀ z : ℝ, ‖velocity A h Y z‖ ≤ M) (r t : ℝ) :
    ‖atSlice A h r t Y - Y‖ ≤ M * |t - r| := by
  have hn := (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := view A h Y) (f' := velocity A h Y) (C := M)
    (fun z _ => (view_deriv A h Y z).hasDerivWithinAt)
    (fun z _ => hv z) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,← view_atSlice A h r t Y,← view_sub,view_norm] at hn
  exact hn

theorem atSlice_bracket (A : Path E) (h r t : ℝ) (Y : E →L[ℂ] E) :
    ‖Y * atSlice A h r t Y - atSlice A h r t Y * Y‖ =
      ‖view A h Y r * view A h Y t - view A h Y t * view A h Y r‖ := by
  rw [← view_norm A h _ r,view_sub,view_mul,view_mul,view_atSlice]
end General

#print axioms expect_initial
#print axioms atSlice_drift
#print axioms atSlice_bracket
end ADM.Slice.Restart
