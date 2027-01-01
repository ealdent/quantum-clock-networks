import TorusCanonicalSurfaceRobust
import TorusCanonicalFiniteLaunch

/-! # Finite lists of normalized, exactly neutral preparations -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open TorusAtlas.Clip.Boundary (particles)
open scoped Classical

/-- Only finitely many initial vectors are needed at a fixed resolution on a
compact set. Each has finite support in the physical occupation basis. -/
theorem book (P : Apparatus ρ w D) {h : ℝ} (hh : 0 < h) (hK : IsCompact K) :
    ∃ L : Finset ↥neutral,
      (∀ y ∈ L, y ∈ particles ∧ ‖y‖ = 1) ∧
      ∀ x ∈ K, ‖x‖ = 1 → ∃ y ∈ L, ‖y-P.initial h x‖ ≤ h := by
  let Y := K ∩ {x | ‖x‖ = 1}
  have hY : IsCompact Y := hK.inter_right (isClosed_eq continuous_norm continuous_const)
  obtain ⟨Z,hz,hZ,hcover⟩ := hY.finite_cover_balls (half_pos hh)
  have hv (x : Z) : ∃ y ∈ particles, ‖y‖ = 1 ∧ ‖P.initial h x - y‖ < h/2 :=
    Spectrum.normalize_near (((P.initial h).norm_map x).trans (hz x.property).2) (half_pos hh)
  choose v hv using hv
  letI := hZ.fintype
  refine ⟨Finset.univ.image v,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hv x).1,(hv x).2.1⟩
  intro x hx hu
  obtain ⟨z,hz',hh'⟩ := mem_iUnion₂.mp (hcover (show x ∈ Y from ⟨hx,hu⟩))
  let z' : Z := ⟨z,hz'⟩
  refine ⟨v z',Finset.mem_image.mpr ⟨z',Finset.mem_univ _,rfl⟩,?_⟩
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.initial h z) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
  exact ((add_lt_add (_root_.Metric.mem_ball.mp hh') (hv z').2.2).trans_eq
    (add_halves _)).le

#print axioms book
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
