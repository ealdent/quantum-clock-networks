import HorizontalGaugePatch

/-! # The actual ADM bracket with a locally compensated insertion -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048

set_option maxRecDepth 3500
namespace Patch
variable (u : Interaction) (Λ : ℝ) (i : I) {N η : R} {f : V → R}

def operator (N η : R) :=
  br (H u Λ N) (mult (region.constant η * meter i))

def Covers (N η : R) (f : V → R) := ∀ y, f y * (N * η) = f y

theorem Covers.pair (hc : Covers N η f) (z : Q) (k : Slot) :
    region.calculus.value z
      (γ N (region.constant η * meter i) (region.constant (f k.2) * label i k.1)) =
    response z i f k := by
  rw [gamma_symm]
  let a := region.constant (f k.2) * label i k.1
  let b := region.constant η * meter i
  change (ofLabel (γ N a b)).val z = _
  rw [← pairAt_label,pairAt_eval,momentumAt_label,momentumAt_label]
  change pairing (region.mom z a) (weightedPush N η z i) = _
  rw [← region.euler]
  unfold a
  rw [Region.velocity_mul,Region.velocity_const,Region.read_const,zero_mul,zero_add,
    rate,←mul_assoc,hc k.2]
  rfl

private theorem comm_iff (A B C : Operator) : Commute (A-B) C ↔ br A C = br B C := by
  change (A-B)*C = C*(A-B) ↔ _
  rw [LinearMap.ext_iff,LinearMap.ext_iff]
  apply forall_congr'
  intro ψ
  simp only [Module.End.mul_apply,LinearMap.sub_apply,map_sub,br_apply]
  exact sub_eq_sub_iff_sub_eq_sub

theorem Covers.commute (hc : Covers N η f) (k : Slot) :
    Commute (operator u Λ i N η - drive u Λ i) (measured (label i k.1) (f k.2)) := by
  have he : operator u Λ i N η = br (gravK N) (mult (region.constant η * meter i)) := by
    rw [operator,H_base,br,br,add_mul,mul_add,mult_comm]
    abel
  rw [comm_iff,he,principal,measured,gravK_double]
  congr 1
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext z
  rw [mult_apply,mult_apply,hc.pair i z k,response_pair]

theorem Covers.poly (hc : Covers N η f) (P : Expr) :
    Commute (operator u Λ i N η - drive u Λ i) (P.action i f) := by
  induction P with
  | number d => exact (Commute.one_right _).smul_right (d:ℂ)
  | slot k => exact hc.commute u Λ i k
  | plus p q hp hq => exact hp.add_right hq
  | times p q hp hq => exact hp.mul_right hq

theorem Covers.same (hc : Covers N η f) (P : Expr) :
    br (operator u Λ i N η) (P.action i f) = br (drive u Λ i) (P.action i f) := by
  exact (comm_iff _ _ _).mp (hc.poly u Λ i P)

#print axioms Covers.same
end Patch
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
