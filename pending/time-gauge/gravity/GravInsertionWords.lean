import GravInsertionDivergence

/-! # Every finite word has a unique incoming cylinder on each Chern slice -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable (u : Interaction) (r : Critical u)

theorem rearrange_joint {A : Operator u} (h : Built u r A) (b : Test u) :
    ∃ z : Test u, ∀ w : ℝ, ∀ p : Test u,
      poly (surface u r w b * surface u r w (A p)) =
      poly (surface u r w z * surface u r w p) := by
  induction h generalizing b with
  | one => exact ⟨b,fun _ _ => rfl⟩
  | position a =>
    refine ⟨OrderTest.times b a,fun w p => ?_⟩
    change poly (surface u r w b * surface u r w (OrderTest.times a p)) = _
    rw [surface_mul,surface_mul,mul_assoc]
  | normal N =>
    refine ⟨0,fun w p => ?_⟩
    rw [normal_zero,map_zero,mul_zero,zero_mul]
  | spatial Z =>
    refine ⟨(-1:ℂ) • spatialOp u r Z b,fun w p => ?_⟩
    rw [spatial_at,map_smul,spatial_at,smul_mul_assoc,map_smul,neg_one_smul ℂ]
    have e := HalfFock.Variance.poly_D Z (surface u r w b * surface u r w p)
    rw [HalfFock.D_mul,map_add] at e
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
  | add _ _ ih ik =>
    obtain ⟨v,hv⟩ := ih b
    obtain ⟨y,hy⟩ := ik b
    refine ⟨v+y,fun w p => ?_⟩
    rw [LinearMap.add_apply,map_add,map_add,mul_add,map_add,hv,hy,add_mul,map_add]
  | scale a _ ih =>
    obtain ⟨v,hv⟩ := ih b
    refine ⟨a • v,fun w p => ?_⟩
    rw [LinearMap.smul_apply,map_smul,map_smul,mul_smul_comm,map_smul,hv,smul_mul_assoc,map_smul]
  | comp _ _ ih ik =>
    obtain ⟨v,hv⟩ := ih b
    obtain ⟨y,hy⟩ := ik v
    exact ⟨y,fun w p => (hv w _).trans (hy w p)⟩

def Represents (A : Operator u) (b : Test u) :=
  ∀ p : Test u, universal u r (A p) = universal u r (multiply u b p)

theorem effective {A : Operator u} (h : Built u r A) : ∃ b, Represents u r A b := by
  obtain ⟨b,hb⟩ := rearrange_joint u r h (start _)
  refine ⟨b,fun p => real_ext fun w => ?_⟩
  rw [universal_eval,universal_eval,physical_at,physical_at]
  change _ = poly (surface u r w (OrderTest.times b p))
  rw [surface_mul,← hb,surface_start,one_mul]

theorem effective_unique {A : Operator u} {b d : Test u} (h : Represents u r A b)
    (k : Represents u r A d) (w : ℝ) : surface u r w b = surface u r w d := by
  apply sub_eq_zero.mp
  apply separating
  intro f
  obtain ⟨p,rfl⟩ := surface_surj u r w f
  have e := (universal_eq_iff u r _ _).mp ((h p).symm.trans (k p)) w
  change poly (surface u r w (OrderTest.times b p)) =
    poly (surface u r w (OrderTest.times d p)) at e
  rw [surface_mul,surface_mul] at e
  rw [sub_mul,map_sub,e,sub_self]

theorem budget_unique {A : Operator u} {b d : Test u} (h : Represents u r A b)
    (k : Represents u r A d) : budget u r b = budget u r d := by
  have e : universal u r (OrderTest.square b) = universal u r (OrderTest.square d) := by
    apply real_ext
    intro w
    rw [universal_eval,universal_eval,physical_at,physical_at,OrderTest.square,OrderTest.square,
      surface_mul,surface_mul,surface_conj,surface_conj,effective_unique u r h k]
  rw [budget,budget,packet_apply,packet_apply,e]

theorem budget_lower (b : Test u) : ‖packet u r b‖^2 ≤ budget u r b := by
  suffices ‖packet u r b‖^2 ≤ 1 * budget u r b by simpa using this
  apply integrate_joint
  filter_upwards [packet_gaussian u r b,packet_gaussian u r (OrderTest.square b)] with t h k
  filter_upwards [h,k] with w e f
  rw [e,f]
  simp only [gaussian,LinearMap.comp_apply,OrderTest.square,surface_mul,surface_conj]
  have g := HalfFock.Insertion.schwarz (Real.sqrt t) (surface u r w b) 1
  have a : HalfFock.adj 1 = 1 := by
    simpa only [map_one,HalfFock.lit_one] using HalfFock.adj_lit 1
  simpa only [mul_one,a,HalfFock.Variance.moment_one,Complex.one_re,one_mul] using g
#print axioms rearrange_joint
#print axioms effective
#print axioms effective_unique
#print axioms budget_unique
#print axioms budget_lower
end ADM.Quantum.GravJoint.Local
