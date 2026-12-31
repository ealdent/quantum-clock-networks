import TorusCanonicalShearGatePulse

/-! # The exact two controlled orders and their corrected amplitudes -/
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

open Pair.Sample (IsPOVM ev)

/-- The TT operation undoing the parity transducer after a click.
A global factor i in arm 1 is left unchanged. -/
def restore (i : Site) (b : Fin 2) : End := if b = 0 then S i else S i * Z i

theorem restore_unit (i : Site) (b : Fin 2) : restore i b ∈ unitary End := by
  unfold restore
  split
  · exact S_unit i
  · exact (unitary End).mul_mem (S_unit i) (Z_unit i)

def corrected (i : Site) (G : End) (b : Fin 2) : End :=
  restore i b * arm (interact i G) (S i) 1 b

def effect (i : Site) (G : End) := Causal.effect (interact i G) (S i) 1

theorem valid (g : IsSelfAdjoint G) (z : Commute (Z i) G) : IsPOVM (effect i G) :=
  order_povm (interact_unit g z) (S_unit i) norm_one

theorem probability (i : Site) (G : End) (b : Fin 2) (x : ↥neutral) :
    ev x (effect i G b) = ‖corrected i G b x‖^2 := by
  rw [effect,Causal.born,corrected,ContinuousLinearMap.mul_apply,apply_norm (restore_unit i b)]

theorem complete (g : IsSelfAdjoint G) (z : Commute (Z i) G) :
    Complete (corrected i G) := by
  have e (b : Fin 2) : star (corrected i G b) * corrected i G b = effect i G b := by
    let A := arm (interact i G) (S i) 1 b
    change star (restore i b * A) * (restore i b * A) = star A * A
    rw [star_mul (restore i b) A,mul_assoc,← mul_assoc (star (restore i b)),
      (unitary.mem_iff.mp (restore_unit i b)).1,one_mul]
  unfold Complete
  simp_rw [e]
  exact (valid g z).3

theorem corrected_zero (z : Commute (Z i) G) (s : Commute (S i) G) :
    corrected i G 0 = (1/2:ℂ) • (kick 1 G + kick (-1) G) := by
  rw [corrected,restore,if_pos rfl,Causal.arm_zero,one_smul,interact_branch z,
    swap_sum (show Commute (S i) (kick 1 G) from kick_intertwine 1 s.eq)
      (show Commute (S i) (kick (-1) G) from kick_intertwine (-1) s.eq),
    sc_right,← mul_assoc,S_sq,one_mul]

theorem corrected_one (z : Commute (Z i) G) (s : Commute (S i) G) :
    corrected i G 1 = (1/2:ℂ) • (kick 1 G - kick (-1) G) := by
  have e : S i * Z i * (Z i * S i) = 1 := by
    rw [← mul_assoc,mul_assoc (S i),Z_sq,mul_one,S_sq]
  rw [corrected,restore,if_neg (by decide : (1:Fin 2) ≠ 0),Causal.arm_one,
    one_smul,interact_branch z,
    swap_diff (show Commute (Z i) (kick 1 G) from kick_intertwine 1 z.eq)
      (show Commute (Z i) (kick (-1) G) from kick_intertwine (-1) z.eq)
      (show Commute (S i) (kick 1 G) from kick_intertwine 1 s.eq)
      (show Commute (S i) (kick (-1) G) from kick_intertwine (-1) s.eq),
    sc_right,← mul_assoc,e,one_mul]

#print axioms complete
#print axioms probability
#print axioms corrected_zero
#print axioms corrected_one
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
