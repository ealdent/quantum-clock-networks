import GowdyVolumeDiscriminateBase

/-! # The two finite quantizations disagree in a volume experiment -/
noncomputable section
namespace ADM.Gowdy.VolumeDiscriminate
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeAccel VolumeFlow VolumeConvex VolumeTrace
open Set MeasureTheory ArealWindow
open ArealFourier (fourier tensor)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B : Model E} {x z : Kin E} {a b r l R : ℝ}

open VolumeGraph VolumeRotor
variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "L" => lattice N m δ η hbar
local notation "A₁" => regulator N m δ η hbar
local notation "A₂" => VolumeMoving.physical L

/-- At launch area one (`a = 0`) the two coordinate labels agree.
For other launch times the comparison is at equal numerical labels. -/
theorem distinguish (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) (hlr : l < r) :
    ∃ x : Kin (fixed L), Witness A₁ l r x ∧ VolumeRotor.Product x ∧
      ∀ a : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, 0 < s → s < d → ∃ c,
        above A₁ a x (a-s) c + above A₁ a x (a+s) c <
        above A₂ a x (a-s) c + above A₂ a x (a+s) c := by
  obtain ⟨u,_,_,hu⟩ := rotor_preparation hN hm hδ hη hℏ
  obtain ⟨f,g,h⟩ := prepare hlr
  have hw := hu l r f g h
  refine ⟨tensor f u,hw,tensor_product f u,fun a => ?_⟩
  have hs := VolumeMoving.physicalSplit L
  have hz : TimesK (tensor g u) (tensor f u) := h.reciprocal.tensor_eq u
  obtain ⟨hx,hb⟩ := prepared_band h u
  have hf := first_tensor h.finite u
  have hR := add_nonneg (abs_nonneg l) (abs_nonneg r)
  have hcv := hs.clock_convex a hR hz hx hb hf
  have hp := fun t => first_preserved hs.expansion a t hR hz hx hb hf
  obtain ⟨d,hd,hcon⟩ := hw.concave a
  refine ⟨d,hd,fun s hs' hsd => detect (hw.finite a) hp (midpoint hcon hcv ?_ hs' hsd)⟩
  simp only [clock,(history A₁).self,(history A₂).self]

#print axioms distinguish

end ADM.Gowdy.VolumeDiscriminate
