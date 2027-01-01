import TorusCanonicalShearGateOracle

/-! # The two graph strokes at fixed masks -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}

namespace Synthesis
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Ports)
open ADM.Slice.Pair (Op)

variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}


def plain (hu : P ∈ unitary End) : Device :=
  (ADM.Slice.Pointer.parallel (Causal.gate hu) (Causal.gate hu)).toContinuousLinearEquiv.toContinuousLinearMap

theorem plain_sim (hu : P ∈ unitary End) : Sim (plain hu) P 0 := by
  let G := ADM.Slice.Pointer.parallel (Causal.gate hu) (Causal.gate hu)
  have eq (v : Port) : plain hu v = G v := rfl
  have hk : star (plain hu) * plain hu = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (plain hu).norm_map_iff_adjoint_comp_self.mp G.norm_map
  refine ⟨unitary.mem_iff.mpr ⟨hk,?_⟩,hu,fun x => ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := G.surjective v
    rw [← eq y,← ContinuousLinearMap.mul_apply,mul_assoc,hk,mul_one,
      ContinuousLinearMap.one_apply]
  · change ‖join (P x) (P 0) - join (P x) 0‖ ≤ _
    rw [map_zero,sub_self,norm_zero,zero_mul]

theorem bare_send (J : Reserve E) (R n : ℕ) (L : Marks) (b : Source) (l : ℝ) :
    send J R n L 1 b l = kick l (carrierOp J R L (b.field n)).val := by
  rw [send,jointOp,jordan,one_mul,mul_one,← two_smul ℂ,smul_smul,
    one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

def fixed (J : Reserve E) (R n : ℕ) (L : Marks) (b : Source) (l : ℝ) : Device :=
  plain (kick_unitary l (carrierOp_self J R L _ (b.field_sa n)))

theorem fixed_cost (J : Reserve E) (R n : ℕ) (L : Marks) (b : Source) (l : ℝ) :
    Sim (fixed J R n L b l) (send J R n L 1 b l) 0 := by
  rw [bare_send]; exact plain_sim _

#print axioms plain_sim
#print axioms fixed_cost
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
