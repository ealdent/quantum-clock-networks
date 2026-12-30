import ShapePowerBase

/-! # The curvature ratio is a spatial scalar. Its volume integral against the scalar
field transforms by the contragredient action on the smearing. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem ratio_volume : invariantRatio * metric.v^2 = ShapeTime.fourth := by
  rw [invariantRatio,mul_assoc,← mul_pow,mul_comm metric.w,metric.volume,one_pow,mul_one]

theorem ratio_move (z : Q) (X : Vec R) :
    region.velocity z invariantRatio ((tangent X).X z) =
      chart.dir X (region.read z invariantRatio) := by
  have h := congrArg (fun a => region.velocity z a ((tangent X).X z)) ratio_volume
  dsimp only at h
  rw [ShapeTime.move_fourth,← ratio_volume] at h
  simp only [pow_two,Region.velocity_mul,map_mul,ShapeTime.move_v,read_v,
    densityRate,Electric.Chart.dir_mul] at h
  have e : (region.velocity z invariantRatio ((tangent X).X z) -
      chart.dir X (region.read z invariantRatio)) * ((g z).v * (g z).v) = 0 := by
    rw [sub_mul]
    apply sub_eq_zero.mpr
    have q := eq_sub_of_add_eq h
    rw [q]
    ring
  have a := congrArg (· * ((g z).w * (g z).w)) e
  dsimp only at a
  rw [zero_mul,mul_assoc,mul_mul_mul_comm,(g z).volume,one_mul,mul_one] at a
  exact sub_eq_zero.mp a

theorem ratio_pow_move (z : Q) (X : Vec R) (j : ℕ) :
    region.velocity z (invariantRatio ^ j) ((tangent X).X z) =
      chart.dir X (region.read z (invariantRatio ^ j)) := by
  induction j with
  | zero =>
    rw [pow_zero,map_one,dir_one]
    simpa only [map_one] using region.velocity_const z ((tangent X).X z) 1
  | succ j ih =>
    rw [pow_succ,Region.velocity_mul,map_mul,Electric.Chart.dir_mul,ih,ratio_move]
    ring

theorem insertion_move (z : Q) (X : Vec R) (j : ℕ) :
    region.velocity z (metric.v * scalar * invariantRatio ^ j) ((tangent X).X z) =
      densityRate chart X (region.read z (metric.v * scalar * invariantRatio ^ j)) := by
  have e : region.velocity z scalar ((tangent X).X z) = chart.dir X (phi z) := by
    rw [velocity_scalar,tangent_X,project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
    rfl
  rw [Region.velocity_mul,Region.velocity_mul,ShapeTime.move_v,ratio_pow_move,e]
  simp only [densityRate,Electric.Chart.dir_mul,map_mul,read_v,read_scalar]
  ring

theorem insertion_D (X : Vec R) (N : R) (j : ℕ) :
    D X (insertion N j) = Complex.I • insertion (chart.dir X N) j := by
  let a := metric.v * scalar * invariantRatio ^ j
  have av (z : Q) : v₀ z ((tangent X).S (region.constant N * a)) =
      -v₀ z (region.constant (chart.dir X N) * a) := by
    rw [(tangent X).value]
    change pairing (region.mom z _) ((tangent X).X z) = -avg (region.read z _)
    rw [← region.euler,Region.velocity_mul,Region.velocity_const,Region.read_const,
      zero_mul,zero_add,map_mul (region.read z),Region.read_const]
    unfold a
    rw [insertion_move]
    exact smear_density chart X integral (region.read z a) N
  rw [insertion,insertion,D_atom]
  apply Subtype.ext
  funext z
  rw [w_smul,w_smul,atom_apply,atom_apply,av,Complex.ofReal_neg,neg_mul_neg]

theorem insertion_spatial (j : ℕ) : Spatial (insertion 1 j) := by
  intro X
  rw [insertion_D,dir_one,insertion,map_zero,zero_mul,atom_zero,smul_zero]

#print axioms insertion_D
#print axioms insertion_spatial

end ADM.Quantum.Response.Order
