import ShapeDensity
import InvariantConformal
import HalfLapseWeight

/-! The squared norm of the momentum *density* has weight two under shifts
and vanishing response to every local conformal change. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

open Filter
open scoped Topology

theorem fourth_identity : fourth = metric.v * density := by
  rw [density,← mul_assoc,metric.volume,one_mul]

theorem scale_v (z : Q) (f : R) :
    region.velocity z metric.v (scale z f) = (3/2:ℝ) • (f * (g z).v) := by
  have h : Sym (f • (g z).q) := fun i j => congrArg (f * ·) ((g z).sq i j)
  rw [velocity_v,scale,project_pack _ h,unpack_pack]
  change (g z).dv (both (g z).b (f • (g z).q)) = _
  rw [Invariant.raised,Metric.dv,pair_mul,(g z).trace_dim]
  apply eval_ext
  intro x
  simp only [map_mul,map_ofNat,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  ring

theorem scale_fourth (z : Q) (f : R) :
    region.velocity z fourth (scale z f) = 0 := by
  rw [fourth_identity,Region.velocity_mul,scale_v,scale_density,read_v]
  apply eval_ext
  intro x
  simp only [map_add,map_mul,map_smul,map_zero,smul_eq_mul]
  ring

theorem move_v (z : Q) (X : Vec R) :
    region.velocity z metric.v ((tangent X).X z) = densityRate chart X (g z).v := by
  rw [velocity_v,tangent_X,project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
  exact (g z).vol_rate X

theorem move_fourth (z : Q) (X : Vec R) :
    region.velocity z fourth ((tangent X).X z) = chart.dir X (region.read z fourth) +
      2 * chart.div X * region.read z fourth := by
  rw [fourth_identity,Region.velocity_mul,move_v,move_density,map_mul,read_v,Electric.Chart.dir_mul]
  unfold densityRate
  ring

theorem g_ext {y z : Q} (h : (g y).q = (g z).q) : g y = g z := by
  change (unpack y.val).1 = (unpack z.val).1 at h
  unfold g
  congr 1

theorem momentum_metric {y z : Q} (h : (g y).q = (g z).q) :
    region.mom y Chern.label = region.mom z Chern.label := by
  apply region.calculus.separate
  intro v
  apply (region.first_var y Chern.label v).unique
  apply (region.first_var z Chern.label v).congr_of_eventuallyEq
  filter_upwards [region.near _ y.property v,region.near _ z.property v] with t hy hz
  have he : (g (region.move y v t)).q = (g (region.move z v t)).q := by
    rw [Region.move,dif_pos hy,Region.move,dif_pos hz]
    funext i j
    exact congrArg (· + t • project region.flip v (some (i,j))) (congrFun (congrFun h i) j)
  rw [Chern.read_label,Chern.read_label,g_ext he]

theorem fourth_metric {y z : Q} (h : (g y).q = (g z).q) :
    region.read y fourth = region.read z fourth := by
  rw [read_fourth,read_fourth,h,Chern.cotangent,momentum_metric h]
  rfl

#print axioms scale_fourth
#print axioms move_fourth
#print axioms fourth_metric
end ADM.Quantum.ShapeTime
