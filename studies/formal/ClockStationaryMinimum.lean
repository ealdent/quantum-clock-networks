import Formal.ClockStationaryNecessary

/-!
Exact minimum for faithful markers. Different degeneracies may
share a marker energy, while different preparation energies cannot.
The zero-coupling case is handled separately.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable {F K : Operator X} {a : ℝ}
variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)

include f s c in
theorem minimum {E : I → ℝ} (B : Bands K E) (q : ∀ i, Spectrum.Level K (E i)) (j : a ≠ 0) :
    IsLeast (sizes F K a) (Fintype.card I) := by
  refine ⟨⟨_,_,_,_,rfl,admissible B a f s c⟩,?_⟩
  rintro d ⟨Y,inst,R,V,rfl,w⟩
  let D := Reservoir.energyBasis w.1
  have g (i : I) : ∃ x, D.energy x = -(a*E i) := by
    obtain ⟨x,h⟩ := Storage.cover D _ (forced f s w (q i))
    exact h.symm ▸ x.property
  choose l h using g
  have t : Function.Injective l := by
    intro i k e
    have b := h i
    rw [e,h] at b
    exact B.distinct (mul_left_cancel₀ j (neg_injective b.symm))
  exact (Fintype.card_le_of_injective l t).trans_eq (Fintype.card_fin _)

theorem trivial_marker (K : Operator X) (f : SymmetricOp F) :
    1 ∈ sizes F K 0 := by
  let V := Universal.tensor X (Meter.ket ())
  have l (u : X → ℂ) : weight (V u) = weight u := by
    change weight (product u (Meter.ket ())) = _
    rw [mass_product,Reservoir.ket_weight,mul_one]
  have b : SymmetricOp (0 : Operator Unit) := zero_herm _
  have r (u : X → ℂ) : V (F u) = Witness.joined F 0 (V u) := by
    change product (F u) _ = Witness.joined F 0 (product u _)
    rw [Universal.tensor_action]
    funext p
    simp [product]
  refine ⟨Unit,_,0,V,Fintype.card_unit,b,l,?_,?_⟩
  · simpa using r
  simpa using (preserve V l f (Witness.joined_sym _ _ f b)).mpr r

end ClockNetwork.Stationary
