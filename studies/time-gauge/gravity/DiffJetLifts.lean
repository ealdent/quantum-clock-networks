import DiffJetOutput
import DiffJetDiffeomorphism

/-! # Actual smooth inverse lifts and their coordinate polynomials -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

/-- Smooth periodic displacements defining mutually inverse global lifts. -/
structure Inverse (a b : Field) : Prop where
  left : lift b ∘ lift a = id
  right : lift a ∘ lift b = id

variable {a b c d : Field}

theorem Inverse.of_homeomorph {e : Point ≃ₜ Point} (he : ⇑e = lift a)
    (hs : ContDiff ℝ ∞ e.symm) : ∃ b, Inverse a b := by
  have hi (x : Point) (i : Fin 3) :
      e.symm (x + (2 * Real.pi) • TorusSpace.axis i) =
      e.symm x + (2 * Real.pi) • TorusSpace.axis i := by
    apply e.injective
    rw [Homeomorph.apply_symm_apply,he,lift_period,← he,Homeomorph.apply_symm_apply]
  let b : Field := fun i => ⟨fun x => (e.symm x - x) i,
    contDiff_pi.mp (hs.sub contDiff_id) i,by
      intro j x
      simp only [hi,add_sub_add_right_eq_sub]⟩
  have eb : lift b = ⇑e.symm := by
    funext x
    change x + (e.symm x - x) = e.symm x
    exact add_sub_cancel _ _
  refine ⟨b,?_⟩
  constructor
  · rw [eb,← he]; exact funext e.symm_apply_apply
  · rw [eb,← he]; exact funext e.apply_symm_apply

theorem Inverse.symm (h : Inverse a b) : Inverse b a := ⟨h.right,h.left⟩

theorem Inverse.compose (h : Inverse a b) (h' : Inverse c d) :
    Inverse (Three.compose c a) (Three.compose b d) := by
  constructor
  · rw [lift_compose,lift_compose,Function.comp_assoc,← Function.comp_assoc (lift d),
      h'.left,Function.id_comp,h.left]
  · rw [lift_compose,lift_compose,Function.comp_assoc,← Function.comp_assoc (lift a),
      h.right,Function.id_comp,h'.right]

theorem Inverse.inverts (h : Inverse a b) (x : Point) (k : ℕ) :
    Inverts k x (lift a) (lift b) :=
  .of_local (lift_at _ _ _) (lift_at _ _ _) (by rw [h.left]) (by rw [h.right])

theorem Inverse.regular (h : Inverse a b) : Regular a :=
  fun x => (h.inverts x 1).invertible le_rfl

theorem Inverse.coordinate (h : Inverse a b) (x : Point) :
    Three.coordinate a x = mean a + ∑ j : Fin 3, axis 4 8 (lift a) (lift b) x (TorusSpace.axis j) :=
  coordinate_axis (h.inverts _ _)

/-- The normalization and gain for actual periodic diffeomorphisms and their actual inverses. -/
theorem Inverse.eighth (h : Inverse a b) (h' : Inverse c d) (x : Point) :
    (∑ i : Fin 3, axis 4 8 (lift (Three.compose c a)) (lift (Three.compose b d)) x
      (TorusSpace.axis i)) -
    (∑ i : Fin 3, axis 4 8 (lift a) (lift b) x (TorusSpace.axis i)) =
    axes (shiftTable 4 8 (x,jets 4 (lift a) x,jets 8 (lift c) (lift a x))) := by
  have e := change h.regular h'.regular x
  rw [(h.compose h').coordinate,h.coordinate,add_sub_add_comm] at e
  exact add_left_cancel e

#print axioms Inverse.of_homeomorph
#print axioms Inverse.compose
#print axioms Inverse.inverts
#print axioms Inverse.eighth
end Three
end ADM.DiffJet
