import TorusCanonicalShearGateLocal

/-! # A controlled unitary using an occupied gravitational mode pair -/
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
variable (i : Site) {U V X Y : End}

/-- The positive parity projection of a pair of opposite signed TT modes. -/
def evenPair : End := (1/2:ℂ) • (1 + Z i)

theorem sc_left (z : ℂ) (A B : End) : (z • A) * B = z • (A*B) := rfl
theorem sc_right (A : End) (z : ℂ) (B : End) : A * (z • B) = z • (A*B) := by
  apply ContinuousLinearMap.ext;intro x;exact map_smul A z (B x)

theorem even_sa : IsSelfAdjoint (evenPair i) := by
  change star (evenPair i) = _
  rw [evenPair,star_smul,star_add (1:End) (Z i),star_one,(Z_sa i).star_eq]
  simp

theorem even_sq : evenPair i * evenPair i = evenPair i := by
  rw [evenPair,sc_left,sc_right,add_mul,one_mul,mul_add,mul_one,Z_sq]
  module

theorem odd_sq : (1 - evenPair i) * (1 - evenPair i) = 1 - evenPair i := by
  rw [sub_mul,one_mul,mul_sub,mul_one,even_sq,sub_self,sub_zero]

theorem even_odd : evenPair i * (1 - evenPair i) = 0 := by
  rw [mul_sub,mul_one,even_sq,sub_self]

theorem odd_even : (1 - evenPair i) * evenPair i = 0 := by
  rw [sub_mul,one_mul,even_sq,sub_self]

theorem even_comm (h : Commute (Z i) U) : Commute (evenPair i) U := by
  change evenPair i * U = U * evenPair i
  rw [evenPair,sc_left,sc_right,add_mul,mul_add,h.eq,one_mul,mul_one]

theorem odd_comm (h : Commute (Z i) U) : Commute (1-evenPair i) U := by
  change (1-evenPair i) * U = U * (1-evenPair i)
  rw [sub_mul,mul_sub,(even_comm i h).eq,one_mul,mul_one]

theorem even_swap : S i * evenPair i = (1-evenPair i)*S i := by
  rw [evenPair,sc_right,sub_mul,sc_left,add_mul,mul_add,
    mul_one,one_mul,anti]
  module

theorem odd_swap : S i * (1-evenPair i) = evenPair i * S i := by
  rw [mul_sub,mul_one,even_swap,sub_mul,one_mul,sub_sub_cancel]

def branch (U V : End) : End := U * evenPair i + V * (1-evenPair i)

theorem branch_identity : branch i 1 1 = 1 := by
  rw [branch,one_mul,one_mul,add_sub_cancel]

theorem branch_comp (hX : Commute (Z i) X) (hY : Commute (Z i) Y) :
    branch i U V * branch i X Y = branch i (U*X) (V*Y) := by
  have aux {A B P Q : End} (h : Commute P B) : A*P*(B*Q) = A*B*(P*Q) := by
    rw [← mul_assoc, mul_assoc A P, h.eq,← mul_assoc,mul_assoc]
  rw [branch,branch,branch,add_mul,mul_add,mul_add,
    aux (even_comm i hX),aux (even_comm i hY),aux (odd_comm i hX),aux (odd_comm i hY),
    even_sq,even_odd,odd_even,odd_sq,mul_zero,mul_zero,add_zero,zero_add]

theorem star_comm (h : Commute (Z i) U) : Commute (Z i) (star U) := by
  have e := congrArg star h.eq.symm
  rwa [star_mul U (Z i),star_mul (Z i) U,(Z_sa i).star_eq] at e

theorem branch_star (hU : Commute (Z i) U) (hV : Commute (Z i) V) :
    star (branch i U V) = branch i (star U) (star V) := by
  rw [branch,branch,star_add (U * evenPair i) (V * (1-evenPair i)),star_mul U (evenPair i),
    star_mul V (1-evenPair i),star_sub (1:End) (evenPair i),star_one,(even_sa i).star_eq,
    (even_comm i (star_comm i hU)).eq,(odd_comm i (star_comm i hV)).eq]

theorem branch_unit (hu : U ∈ unitary End) (hv : V ∈ unitary End)
    (hU : Commute (Z i) U) (hV : Commute (Z i) V) :
    branch i U V ∈ unitary End := by
  obtain ⟨hu₁,hu₂⟩ := unitary.mem_iff.mp hu
  obtain ⟨hv₁,hv₂⟩ := unitary.mem_iff.mp hv
  rw [unitary.mem_iff,branch_star i hU hV,branch_comp i hU hV,
    branch_comp i (star_comm i hU) (star_comm i hV),hu₁,hv₁,hu₂,hv₂,branch_identity]
  exact ⟨rfl,rfl⟩

theorem branch_swap (hU : Commute (S i) U) (hV : Commute (S i) V) :
    S i * branch i U V = branch i V U * S i := by
  rw [branch,branch,mul_add,add_mul,← mul_assoc,← mul_assoc (S i) V,
    hU.eq,hV.eq,mul_assoc,mul_assoc V,even_swap,odd_swap,add_comm,mul_assoc,mul_assoc U]
#print axioms branch_unit
#print axioms branch_swap
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
