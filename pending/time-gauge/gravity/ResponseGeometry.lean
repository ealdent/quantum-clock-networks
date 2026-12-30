import ResponseNormal

/-! # Invariance of metric functionals under the purely gravitational contraction -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology

def Geometry (a : L) := ∀ z p, region.calculus.value (fixed z p) a = region.calculus.value z a

variable {a b : L} {z w : Q}

theorem fixed_eq (h : (g z).q = (g w).q) : fixed z (phi w) = w := by
  apply Subtype.ext
  change pack ((g z).q,phi w) = w.val
  rw [h,data_eq]

theorem Geometry.metric (ha : Geometry a) (h : (g z).q = (g w).q) :
    region.calculus.value z a = region.calculus.value w a := by
  rw [← ha z (phi w),fixed_eq h]

theorem Geometry.mom (ha : Geometry a) (h : (g z).q = (g w).q) :
    region.mom z a = region.mom w a := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  apply (region.first_var z a v).unique
  apply (region.first_var w a v).congr_of_eventuallyEq
  filter_upwards [region.near _ z.property v,region.near _ w.property v] with s hz hw
  apply ha.metric
  funext i j
  change (region.move z v s).val (some (i,j)) = (region.move w v s).val (some (i,j))
  rw [Region.move,Region.move,dif_pos hz,dif_pos hw]
  exact congrArg (· + s • project region.flip v (some (i,j))) (congrFun (congrFun h i) j)

theorem Geometry.no_scalar (ha : Geometry a) (z : Q) : region.mom z a none = 0 := by
  let v : Fields J := vert (region.mom z a none)
  have e : pairing (region.mom z a) v = 0 := by
    apply (region.first_var z a v).unique
    apply (hasDerivAt_const (0:ℝ) (region.calculus.value z a)).congr_of_eventuallyEq
    filter_upwards [move_line z (0,region.mom z a none) (fun _ _ => rfl)] with t ht
    apply ha.metric
    funext i j
    change (region.move z (pack (0,region.mom z a none)) t).val (some (i,j)) = z.val (some (i,j))
    rw [ht,Pi.add_apply,Pi.smul_apply]
    change _ + t • (0:R) = _
    rw [smul_zero,add_zero]
  apply avg_square
  rw [pairing_unpack] at e
  change avg (pair (unpack (region.mom z a)).1 (0:Tensor R) +
    region.mom z a none * region.mom z a none) = 0 at e
  rwa [pair_zero,zero_add] at e

theorem Geometry.contract (ha : Geometry a) (hb : Geometry b) (r : R) :
    Geometry (Half.halfGamma r a b) := by
  intro z p
  have h : (g (fixed z p)).q = (g z).q := rfl
  have hg : g (fixed z p) = g z := rfl
  rw [mixed_value,mixed_value,ha.mom h,hb.mom h,matter_pair,matter_pair,
    gravPair,gravPair,fixed_nu,hg]

theorem curve_geom (r : R) : Geometry (curve r) :=
  fun z p => congrArg avg (fixed_curve z p r)

theorem volume_geom : Geometry metric.v := by
  intro z p
  change avg (region.read (fixed z p) metric.v) = avg (region.read z metric.v)
  rw [read_v,read_v]
  rfl

theorem ricci_geom : Geometry Conformal.curvature := by
  intro z p
  have hg : g (fixed z p) = g z := rfl
  apply congrArg avg
  rw [Conformal.curvature_read,Conformal.curvature_read,hg]

#print axioms Geometry.metric
#print axioms Geometry.mom
#print axioms Geometry.no_scalar
#print axioms Geometry.contract
#print axioms curve_geom
#print axioms volume_geom
#print axioms ricci_geom

end ADM.Quantum.Response
