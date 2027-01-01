import ShapePowerBase

/-! # Local trace action, with the prescribed profile frozen before evaluation -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem Z_fourth (f : L) : Conformal.Z f ShapeTime.fourth = 0 := by
  apply region.extForm
  intro z
  rw [Conformal.read_Z,Conformal.read_field,map_zero]
  exact ShapeTime.scale_fourth z (2*region.read z f)

private theorem right_neg {A : Type} [CommRing A] (x y : A) (h : x+y = 0) : y = -x :=
  eq_neg_of_add_eq_zero_right h

theorem Z_inverse_volume (f : L) : Conformal.Z f metric.w = -(3*f) * metric.w := by
  have e := congrArg (Conformal.Z f) metric.volume
  rw [Conformal.Z_mul,Conformal.Z_v,Derivation.map_one_eq_zero,mul_assoc,
    metric.volume,mul_one] at e
  calc
    _ = metric.w * (metric.v * Conformal.Z f metric.w) := by
      rw [← mul_assoc,mul_comm metric.w,metric.volume,one_mul]
    _ = _ := by
      have u : metric.v * Conformal.Z f metric.w = -(3*f) :=
        right_neg (3*f:L) _ e
      rw [u,mul_comm]

theorem Z_invariantRatio (f : L) :
    Conformal.Z f invariantRatio = -6*f*invariantRatio := by
  rw [invariantRatio,pow_two,Conformal.Z_mul,Z_fourth,Conformal.Z_mul,Z_inverse_volume]
  ring

theorem Z_insertion (f : L) (j : ℕ) :
    Conformal.Z f (metric.v * scalar * invariantRatio ^ j) =
      (3 - 6*(j:L))*f*(metric.v * scalar * invariantRatio ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one,Conformal.Z_mul,Conformal.Z_v,Conformal.Z_scalar,Nat.cast_zero]
    ring
  | succ j ih =>
    rw [pow_succ,← mul_assoc,Conformal.Z_mul,ih,Z_invariantRatio,Nat.cast_succ]
    ring

theorem read_frozen (z : Q) (N : R) : region.read z (Half.lapse (N*sigma z)) = N := by
  rw [Half.read_lapse,mul_assoc,← Half.read_lapse,lapse_unit,mul_one]

theorem insertion_trace (N : R) (j : ℕ) (z : Q) :
    (traceDrift (N*sigma z) (insertion 1 j)).val z =
      ((3:ℂ)/4 - 3*(j:ℂ)/2) * (insertion N j).val z := by
  let a := metric.v * scalar * invariantRatio ^ j
  have t : v₀ z (Conformal.Z (Half.lapse (N*sigma z)) a) =
      (3 - 6*(j:ℝ)) * v₀ z (region.constant N * a) := by
    have h : region.read z (Conformal.Z (Half.lapse (N*sigma z)) a) =
        (3 - 6*(j:ℝ)) • region.read z (region.constant N * a) := by
      unfold a
      rw [Z_insertion,map_mul,map_mul,read_frozen,map_mul (region.read z) (region.constant N),
        Region.read_const]
      apply eval_ext
      intro x
      simp only [map_mul,map_smul,Retarded.read_sub,map_sub,map_ofNat,map_natCast,smul_eq_mul]
      ring
    exact (congrArg avg h).trans (map_smul avg _ _)
  have e := LinearMap.congr_fun (trace_action (N*sigma z) a) seed
  rw [br_apply,mult_seed,trace_seed,map_zero,sub_zero,LinearMap.smul_apply,mult_seed] at e
  rw [insertion,map_one,one_mul,e,w_smul,atom_apply,t,insertion,atom_apply]
  unfold a
  push_cast
  ring

#print axioms Z_invariantRatio
#print axioms Z_insertion
#print axioms insertion_trace

end ADM.Quantum.Response.Order
