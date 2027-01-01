import TorusStaticPoint

/-! # Uniform graph constants for all sufficiently small static tori -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

def ceiling (c r : ℝ) : ℝ :=
  max 1 (max (max (4 * exp (-r)) (positionFactor c r))
    (max (36 * exp (3*r)) (2 * 72 * 1297 * exp (-(3*r)))))

theorem ceiling_continuous (c : ℝ) : Continuous (ceiling c) := by
  unfold ceiling positionFactor shiftSq
  fun_prop

theorem uniform_bounds (w : Window u a) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ e : Hom, ‖e‖ ≤ a → ‖e‖ ≤ 1/768000 → StaticBounds u a e L := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=s-a) (b:=s+a)).bddAbove_image (ceiling_continuous c).continuousOn
  have h : ∀ r : ℝ, |r-s| ≤ a → ceiling c r ≤ L := by
    intro r hr
    rw [abs_le] at hr
    exact hL ⟨r,⟨by linarith,by linarith⟩,rfl⟩
  have h1 : 1 ≤ L := (le_max_left _ _).trans (h s (by simpa using w.pos.le))
  refine ⟨L,h1,?_⟩
  intro e ha he
  constructor
  · exact h1
  · intro r hr x p
    have h' := h r hr
    simp only [ceiling,max_le_iff] at h'
    have hd := inside w ha hr
    exact (slope hd he x p).trans (mul_le_mul_of_nonneg_right h'.2.1.1
      (hessian_nonneg hd he x p))
  · intro r hr x
    have h' := h r hr
    simp only [ceiling,max_le_iff] at h'
    exact (position (inside w ha hr) he x).trans (mul_le_mul_of_nonneg_right h'.2.1.2
      (add_nonneg (mass_pos x) (curve_pos x)))
  · intro r hr p
    have h' := h r hr
    simp only [ceiling,max_le_iff] at h'
    have hd := inside w ha hr
    exact (kinetic_bound hd he p).trans (mul_le_mul_of_nonneg_right h'.2.2.1
      (hessian_nonneg hd he 0 p))
  · intro r hr p
    have h' := h r hr
    simp only [ceiling,max_le_iff] at h'
    exact (momentum (inside w ha hr) p).trans
      (mul_le_mul_of_nonneg_right h'.2.2.2 (mass_pos p))

theorem geometry (w : Window u a) (ha : ‖e‖ ≤ a) (he : ‖e‖ ≤ 1/768000) :
    StaticScaling u a e ∧ ∃ L, StaticBounds u a e L := by
  obtain ⟨L,_,hL⟩ := uniform_bounds w
  exact ⟨rescaling w ha,L,hL e ha he⟩

#print axioms ceiling_continuous
#print axioms uniform_bounds
#print axioms geometry

end ADM.Quantum.Osgood.Static
