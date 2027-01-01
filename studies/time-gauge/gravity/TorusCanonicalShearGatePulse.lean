import TorusCanonicalShearGateControl
import TorusCanonicalSuccessiveBase

/-! # A fixed coupling of the shear observable to the TT pair -/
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


/-- A physical TT-controlled interaction, with no history argument. -/
def interact (i : Site) (G : End) : End := kick 1 (G * Z i)

theorem interact_sa (g : IsSelfAdjoint G) (z : Commute (Z i) G) :
    IsSelfAdjoint (G * Z i) := by
  change star (G * Z i) = _
  rw [star_mul G (Z i),(Z_sa i).star_eq,g.star_eq,z.eq]

theorem interact_unit (g : IsSelfAdjoint G) (z : Commute (Z i) G) :
    interact i G ∈ unitary End := kick_unitary 1 (interact_sa g z)

theorem even_fixed (i : Site) : Z i * evenPair i = evenPair i := by
  rw [evenPair,sc_right,mul_add,mul_one,Z_sq,add_comm]

theorem odd_fixed (i : Site) : Z i * (1-evenPair i) = -(1-evenPair i) := by
  rw [mul_sub,mul_one,even_fixed,evenPair]
  module

theorem kick_neg (G : End) : kick 1 (-G) = kick (-1) G := by
  simp [kick]

/-- The controlled pulse is the exponential of the product operator on the
original physical space. No phase or projection has to be selected externally. -/
theorem interact_branch (z : Commute (Z i) G) :
    interact i G = branch i (kick 1 G) (kick (-1) G) := by
  have he : evenPair i * G = G * Z i * evenPair i := by
    rw [(even_comm i z).eq,mul_assoc,even_fixed]
  have ho : (1-evenPair i) * (-G) = G * Z i * (1-evenPair i) := by
    rw [mul_neg (1-evenPair i) G,(odd_comm i z).eq,mul_assoc,odd_fixed,mul_neg G (1-evenPair i)]
  have hel := kick_intertwine 1 he
  have hol := kick_intertwine 1 ho
  rw [kick_neg] at hol
  have hpos : Commute (Z i) (kick 1 G) := kick_intertwine 1 z.eq
  have hneg : Commute (Z i) (kick (-1) G) := kick_intertwine (-1) z.eq
  rw [interact,branch,← (even_comm i hpos).eq,← (odd_comm i hneg).eq,
    hel,hol,← mul_add,add_sub_cancel,mul_one]

theorem swap_sum (hU : Commute (S i) U) (hV : Commute (S i) V) :
    branch i U V * S i + S i * branch i U V = S i * (U+V) := by
  have e : branch i U V + branch i V U = U+V := by
    rw [branch,branch,mul_sub,mul_sub,mul_one,mul_one]
    abel
  rw [← branch_swap i hV hU,← mul_add,add_comm (branch i V U),e]

theorem swap_diff (zU : Commute (Z i) U) (zV : Commute (Z i) V)
    (hU : Commute (S i) U) (hV : Commute (S i) V) :
    branch i U V * S i - S i * branch i U V = Z i * S i * (U-V) := by
  have e : branch i V U - branch i U V = -(Z i * (U-V)) := by
    rw [branch,branch,mul_sub,mul_sub,mul_one,mul_one,evenPair,
      sc_right,sc_right,mul_add,mul_add,mul_one,mul_one,mul_sub]
    rw [zU.eq,zV.eq]
    module
  rw [← branch_swap i hV hU,← mul_sub,e,mul_neg (S i) (Z i * (U-V)),← mul_assoc,anti,neg_mul (Z i * S i) (U-V),neg_neg]

#print axioms interact_branch
#print axioms swap_sum
#print axioms swap_diff
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
