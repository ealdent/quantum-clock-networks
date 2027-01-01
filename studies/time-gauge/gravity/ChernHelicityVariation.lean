import ChernDerivative
import HJTensorGeometry

/-! At the flat background, only the first variation of each of the two
connection factors survives. All fields here are smooth periodic fields, and
the response uses the integrated Chern–Simons label in the fixed frame. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

private def rate (h : Tensor R) : Connection L :=
  fun i j k => region.linearChange (pack (h,0)) (metric.G i j k)

private def responseField (h : Tensor R) : L :=
  response region.space metric.G (rate h)

private theorem velG (z : Q) {h : Tensor R} (hs : Sym h) (i j k : I) :
    region.velocity z (metric.G i j k) (pack (h,0)) =
      (g z).change (both (g z).b h) i j k := by
  have hq := metric_prolongation z (pack (h,0))
  have hb := (region.prolong z (pack (h,0))).inverse_j metric (g z) hq (read_b z)
  have hc := (region.prolong z (pack (h,0))).connection_j metric (g z)
    (both_sym _ (project_sym (pack (h,0)))) hq hb
  rw [project_pack (h,0) hs,unpack_pack] at hc
  have e := congrFun (congrFun (congrFun hc i) j) k
  simp only [Prolong.connection,Prolong.tensor,Region.prolong_apply,jetG,Prod.mk.injEq] at e
  exact e.2

private theorem test (z : Q) {h : Tensor R} (hs : Sym h) (r : R) :
    pairing (region.mom z label) (pack (h,r)) = 2 * avg (region.read z (responseField h)) := by
  have e := derivative z (both_sym (g z).b hs) r
  rw [both_cancel _ _ (g z).reverse] at e
  rw [e]
  simp only [responseField,response,cyc,tr,diag,act,curvature,slice,dT,rate,
    Pi.sub_apply,Pi.add_apply,map_mul,map_sum,map_add,map_sub,Region.read_space,
    read_G,Region.read_change,velG z hs]

private theorem velG_flat {h : Tensor R} (hs : Sym h) (k i j : I) :
    region.velocity (flat 0) (metric.G k i j) (pack (h,0)) =
      firstKind chart h k i j := by
  rw [velG _ hs,origin_inverse,delta_both]
  have e := (g (flat 0)).lower_first_change hs k i j
  simp only [flat_q, delta_both, origin_connection, Pi.zero_apply, mul_zero, zero_add] at e
  simpa [delta] using e.symm

private theorem vel_sub (z : Q) (v : Fields J) (a b : L) :
    region.velocity z (a-b) v = region.velocity z a v - region.velocity z b v := by
  apply region.unique
  exact (region.jet z a v).sub (region.jet z b v)

def mixed {A : Type} [CommRing A] [Algebra ℝ A] (C : Chart A) (G X : Connection A) : A :=
  cyc fun i j k => tr (slice X i) (dT C j (slice G k) - dT C k (slice G j))

def quad {A : Type} [CommRing A] [Algebra ℝ A] (C : Chart A) (G : Connection A) : A :=
  mixed C G G

private theorem flat_deriv {h w : Tensor R} (hs : Sym h) (hw : Sym w) :
    region.velocity (flat 0) (responseField w) (pack (h,0)) =
      mixed chart (firstKind chart h) (firstKind chart w) := by
  simp only [responseField,response,cyc,mixed,tr,diag,act,slice,curvature,dT,
    Pi.add_apply,Pi.sub_apply,Region.velocity_mul,Region.velocity_add,velocity_sum,
    vel_sub,Region.velocity_space,Region.read_space,map_add,map_mul,map_sub,map_sum,
    read_G,origin_connection,Pi.zero_apply,map_zero,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,Finset.sum_const_zero,rate,Region.read_change,velG_flat hs,velG_flat hw]

theorem hessian_test {h w : Tensor R} (hs : Sym h) (hw : Sym w) (r : R) :
    pairing (region.hess (flat 0) label (pack (h,0))) (pack (w,r)) =
      2 * avg (mixed chart (firstKind chart h) (firstKind chart w)) := by
  have e := region.second_var (flat 0) label (pack (h,0)) (pack (w,r))
  simp_rw [test _ hw] at e
  have u := ((region.jet (flat 0) (responseField w) (pack (h,0))).base.average).const_mul 2
  rw [flat_deriv hs hw] at u
  exact e.unique u

theorem hessian_field {h t : Tensor R} (hs : Sym h) (ht : Sym t)
    (he : ∀ w : Tensor R, Sym w →
      2 * avg (mixed chart (firstKind chart h) (firstKind chart w)) = avg (pair t w)) :
    region.hess (flat 0) label (pack (h,0)) = pack (t,0) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have ep (z : Q) :
      pairing (region.mom z label) (project region.flip v) = pairing (region.mom z label) v := by
    rw [← pairing_project,region.projected (region.mom_symm z label)]
  have e := region.second_var (flat 0) label (pack (h,0)) (project region.flip v)
  simp_rw [ep] at e
  have ed := e.unique (region.second_var (flat 0) label (pack (h,0)) v)
  have ew := hessian_test hs (project_sym v) (unpack (project region.flip v)).2
  rw [Prod.mk.eta,pack_unpack,ed,he _ (project_sym v)] at ew
  have et := pairing_project region (pack (t,0)) v
  rw [project_pack _ ht,pairing_unpack _ (project region.flip v),unpack_pack,
    Symbol.test,Symbol.contract,zero_mul,add_zero] at et
  rw [ew,et]
  rfl

theorem hessian_eq {h : Tensor R} (hs : Sym h) :
    pairing (region.hess (flat 0) label (pack (h,0))) (pack (h,0)) =
      2 * avg (quad chart (firstKind chart h)) :=
  hessian_test hs hs 0

#print axioms hessian_test
#print axioms hessian_field
#print axioms hessian_eq
end ADM.Quantum.Chern.Helicity
