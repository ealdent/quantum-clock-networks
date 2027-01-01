import ShapeHelixValue
import ShapeFourth

/-! Nonempty geometric chart and its degeneration at the flat background. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

open Helix Chern.Family
local notation "κ" => algebraMap ℝ R

def Regular (z : Q) : Prop := ∀ x : Point, 0 < eval x (region.read z fourth)

theorem tested (a b : ℝ) {z : Q} (hq : (g z).q = block (κ a) (X b) (Y b 1))
    (h : ∀ f : R, 2 * ADM.Chern.response chart (g z).G ((g z).change (long f)) =
        -(κ (a*b^2)) * f) :
    Chern.cotangent z 0 0 = -(κ (a*b^2)) := by
  apply separate
  intro f
  have e := Chern.derivative z (long_sym f) 0
  rw [hq,lower_long,pairing_unpack,unpack_pack,Symbol.test,Symbol.contract,mul_zero,add_zero,
    two_mul,← map_add,← two_mul,h] at e
  change avg (pair (Chern.cotangent z) (long f)) = _ at e
  simp [pair,long,Fin.sum_univ_three] at e
  rw [mul_comm f,mul_comm f]
  exact e

theorem helix_regular (φ : R) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a^2-b^2=1) :
    ∃ z : Q, phi z = φ ∧ (g z).q = block (κ a) (X b) (Y b 1) ∧
      Chern.cotangent z 0 0 = -(κ (a*b^2)) ∧ Regular z := by
  obtain ⟨z,hφ,hq,he⟩ := spiral a b ha h φ
  have ht := tested a b hq he
  refine ⟨z,hφ,hq,ht,fun x => fourth_pos z x ?_⟩
  intro hz
  have h0 := congrArg (fun M => M 0 0) hz
  change eval x (Chern.cotangent z 0 0) = 0 at h0
  rw [ht,map_neg] at h0
  change -(a*b^2) = 0 at h0
  exact (by positivity : a*b^2 ≠ 0) (neg_eq_zero.mp h0)

theorem exists_regular (φ : R) : ∃ z : Q, phi z = φ ∧ Regular z := by
  obtain ⟨z,h,_,_,e⟩ := helix_regular φ (5/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z,h,e⟩

private theorem flat_response (D : Connection R) : ADM.Chern.response chart 0 D = 0 := by
  simp [ADM.Chern.response,ADM.Chern.cyc,ADM.Chern.tr,diag,ADM.curvature,act,dT,slice]

theorem flat_momentum (φ : R) : region.mom (flat φ) Chern.label = 0 := by
  have hg : (g (flat φ)).G = 0 := by
    change levi chart delta (g (flat φ)).b = 0
    funext i j k
    simp [levi,firstKind,delta,apply_ite]
  have h0 : pack (0 : Symbol.Field R) = (0 : Fields J) := map_zero packLinear
  rw [← h0]
  apply mom_of_symmetric _ _ _ (fun _ _ => rfl)
  rintro ⟨T,r⟩ ht
  rw [region.euler]
  have he := Chern.derivative (flat φ) (both_sym (g (flat φ)).b ht) r
  rw [both_cancel _ _ (g (flat φ)).reverse,hg,flat_response,map_zero,mul_zero] at he
  rw [he,← pairing_pack,h0,map_zero,LinearMap.zero_apply]

theorem flat_fourth (φ : R) : region.read (flat φ) fourth = 0 := by
  rw [read_fourth,Chern.cotangent,flat_momentum]
  exact zero_pair _

#print axioms helix_regular
#print axioms exists_regular
#print axioms flat_fourth
end ADM.Quantum.ShapeTime
