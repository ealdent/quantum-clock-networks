import DustGeometry
import ADMVolumeSpatial
import ADMLocalTransport

/-! # The dust weight on the whole smooth configuration space

The positive branch is defined without a small-gradient hypothesis.
Its independent-profile derivative is also the residual term in the
spatial transport law after the metric variation has been included.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler Filter
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 780000

theorem B_nonneg (T : R) (z : Q) (x : Point) :
    0 ≤ eval x (region.read z (B T)) := by
  have hz : dot T 1 = 0 := by
    simpa only [constR, map_one] using dot_const T 1
  have h := shift_T T 1 z
  rw [hz, map_zero, mul_zero, sub_zero, one_mul] at h
  rw [← h, deform_energy]
  exact (inverse_positive z x).posSemidef.2 _

theorem one_B_pos (T : R) (z : Q) (x : Point) :
    0 < eval x (region.read z (1 + B T)) := by
  rw [map_add, map_one, map_add, map_one]
  exact add_pos_of_pos_of_nonneg one_pos (B_nonneg T z x)

def speedInv (T : R) : L := region.invRoot (1 + B T) (one_B_pos T)

theorem read_speedInv (T : R) (z : Q) (x : Point) :
    eval x (region.read z (speedInv T)) =
      (Real.sqrt (eval x (region.read z (1+B T))))⁻¹ := by
  rw [speedInv, Region.read_root, Density.root_eval (one_B_pos T z)]

theorem speedInv_pos (T : R) (z : Q) (x : Point) :
    0 < eval x (region.read z (speedInv T)) := by
  rw [read_speedInv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_B_pos T z x))

theorem speedInv_sq (T : R) : speedInv T ^ 2 * (1 + B T) = 1 := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  rw [map_mul, map_pow, map_one, map_mul, map_pow, map_one, read_speedInv, inv_pow,
    Real.sq_sqrt (one_B_pos T z x).le, inv_mul_cancel₀ (one_B_pos T z x).ne']

theorem speedInv_const (r : ℝ) : speedInv (constR R r) = 1 := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  rw [read_speedInv, B_const, add_zero, map_one, map_one, Real.sqrt_one, inv_one]

theorem velocity_speedInv (T : R) (z : Q) (v : Fields J) :
    region.velocity z (speedInv T) v =
      ((-1/2:ℝ) • (region.read z (speedInv T) ^ 3)) * region.velocity z (B T) v := by
  have h := region.velocity_const z v 1
  rw [map_one] at h
  rw [speedInv, Region.velocity_root, Region.velocity_add, h, zero_add]

theorem speedInv_ultra (T : R) : Ultralocal (speedInv T) := by
  intro z a v
  rw [velocity_speedInv, velocity_speedInv, B_ultra, mul_left_comm]

theorem speedInv_transport (T : R) (X : Vec R) :
    Transport X (speedInv T) (-(speedInv T ^ 3 * dot T (chart.dir X T))) := by
  intro z
  have h := congrArg (region.read z) (speedInv_sq T)
  rw [map_mul, map_pow, map_one] at h
  have d : chart.dir X (region.read z (speedInv T)) =
      ((-1/2:ℝ) • (region.read z (speedInv T) ^ 3)) * chart.dir X (region.read z (B T)) := by
    simp only [Electric.Chart.dir, JetVariation.spatial_root h, map_add, map_one,
      Derivation.map_one_eq_zero, zero_add, Finset.mul_sum, mul_left_comm]
  rw [d, B_spatial, velocity_speedInv,
    show ∀ a : L, region.read z (-a) = -region.read z a from fun _ => rfl, map_mul, map_pow]
  apply eval_ext
  intro x
  simp only [map_mul, map_smul, map_add,
    show ∀ a : R, eval x (-a) = -eval x a from fun _ => rfl, map_ofNat, smul_eq_mul]
  ring

#print axioms B_nonneg
#print axioms read_speedInv
#print axioms speedInv_pos
#print axioms speedInv_sq
#print axioms speedInv_const
#print axioms velocity_speedInv
#print axioms speedInv_ultra
#print axioms speedInv_transport
end ADM.Quantum.Dust
