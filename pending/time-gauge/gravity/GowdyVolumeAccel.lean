import GowdyVolumeAccelStatic
import GowdyVolumeAccelEntangle

/-! # The regulated mean log volume can accelerate negatively

On the cyclic invariant space with at least two spatial sites and
three field values per field, a single radiation vector works for every
nonzero fixed scale momentum. Any prescribed nondegenerate interval
also supports a normalized product packet exhibiting the same effect
for the full signed-scale propagation.

For each chosen initial log area, the mean readout stays finite at all
times, increases at speed at least 3/4, and is strictly concave on an
open interval around the initial time. The packet leaves the set of
product states immediately. The preparation may be reused at another
initial time. No assertion of concavity along the entire orbit is made.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (tensor)

theorem packet_witness {A : Model E} (S : Expansion A) (hs : Signed A (-1))
    {l r : ℝ} (hlr : l < r) :
    ∃ x : Kin E, Witness A l r x ∧ VolumeRotor.Product x ∧
      ∀ a, ∀ᶠ b in 𝓝[≠] a, ¬ VolumeRotor.Product ((history A).U a b x) := by
  obtain ⟨u,_,_,hu⟩ := witness_states S hs
  obtain ⟨f,g,h⟩ := prepare hlr
  have hw := hu l r f g h
  exact ⟨tensor f u,hw,tensor_product f u,fun a =>
    loss_entangles S (observed_loss S h (hw.negative a))
      (norm_ne_zero_iff.mp (h.norm_one.trans_ne one_ne_zero))⟩

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}

local notation "A₀" => lattice N m δ η hbar
local notation "B₀" => regulator N m δ η hbar

theorem rotor_preparation (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) :
    ∃ u : fixed A₀, ‖u‖ = 1 ∧
      (∀ a k : ℝ, k ≠ 0 → deriv (velocity B₀ k a u) a < 0) ∧
      ∀ (l r : ℝ) (f g : Weyl.H), Prepared l r f g → Witness B₀ l r (tensor f u) :=
  witness_states (physicalExpansion A₀)
    (rotor_signs δ η hbar hN hm hδ hη hℏ (by norm_num))

theorem rotor_packet (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) {l r : ℝ} (hlr : l < r) :
    ∃ x : Kin (fixed A₀), Witness B₀ l r x ∧ VolumeRotor.Product x ∧
      ∀ a, ∀ᶠ b in 𝓝[≠] a, ¬ VolumeRotor.Product ((history B₀).U a b x) :=
  packet_witness (physicalExpansion A₀)
    (rotor_signs δ η hbar hN hm hδ hη hℏ (by norm_num)) hlr


#print axioms packet_witness
#print axioms rotor_preparation
#print axioms rotor_packet
end ADM.Gowdy.VolumeAccel
