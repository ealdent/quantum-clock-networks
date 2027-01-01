import ADMVolumeOperators

/-!
# A half-density in the ADM polynomial test algebra

Let v be the local volume density. The second test atom integrates
√v against the fixed coordinate measure of the chart. It is a test
function, with no claim of spatial invariance. Its self-contraction
at lapse one is a nonzero constant, independent of the configuration.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

private theorem read_volume_pos (z : Q) (x : Point) :
    0 < eval x (region.read z metric.v) := by
  rw [read_v]
  exact g_positive z x

def halfDensityInv : L := region.invRoot metric.v read_volume_pos

def halfDensity : L := metric.v * halfDensityInv

theorem read_halfDensityInv (z : Q) (x : Point) :
    eval x (region.read z halfDensityInv) = (Real.sqrt (eval x (g z).v))⁻¹ := by
  rw [halfDensityInv, Region.read_root, Density.root_eval (read_volume_pos z), read_v]

theorem read_halfDensity (z : Q) (x : Point) :
    eval x (region.read z halfDensity) = Real.sqrt (eval x (g z).v) := by
  rw [halfDensity, map_mul, read_v, map_mul, read_halfDensityInv, ← div_eq_mul_inv]
  apply (div_eq_iff (Real.sqrt_pos.mpr (g_positive z x)).ne').mpr
  rw [← sq, Real.sq_sqrt (g_positive z x).le]

theorem inv_sq_volume (z : Q) :
    region.read z halfDensityInv ^ 2 * (g z).v = 1 := by
  apply eval_ext
  intro x
  rw [map_mul, map_pow, map_one, read_halfDensityInv, inv_pow,
    Real.sq_sqrt (g_positive z x).le, inv_mul_cancel₀ (g_positive z x).ne']

/-- The weight by which the Euler derivative of v is scaled at z. -/
def halfWeight (z : Q) : R := half R * region.read z halfDensityInv

theorem velocity_halfDensity (z : Q) (h : Fields J) :
    region.velocity z halfDensity h = halfWeight z * region.velocity z metric.v h := by
  have e : region.velocity z halfDensityInv h =
      ((-1 / 2 : ℝ) • (region.read z halfDensityInv ^ 3)) * region.velocity z metric.v h :=
    region.velocity_root z metric.v h read_volume_pos
  rw [halfDensity, Region.velocity_mul, e, read_v, halfWeight]
  apply eval_ext
  intro x
  have p := congrArg (eval x) (inv_sq_volume z)
  simp only [map_add, map_mul, map_pow, map_one, map_smul, smul_eq_mul] at p ⊢
  rw [show eval x (half R) = 1 / 2 from rfl]
  linear_combination -(eval x (region.read z halfDensityInv) *
    eval x (region.velocity z metric.v h) / 2) * p

theorem halfDensity_mom (z : Q) :
    region.mom z halfDensity = pack (volumeCovector z (halfWeight z)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro h hs
  rw [velocity_halfDensity, velocity_v, project_pack _ hs, unpack_pack,
    Symbol.test, volume_contract]
  rfl

private theorem weight_volume (z : Q) :
    halfWeight z * (g z).v = (1 / 2 : ℝ) • region.read z halfDensity := by
  rw [halfWeight, halfDensity, map_mul, read_v, Algebra.smul_def]
  unfold half
  ring

private theorem weight_pair (z : Q) :
    halfWeight z * halfWeight z * (g z).v = (1 / 4 : ℝ) • (1 : R) := by
  apply eval_ext
  intro x
  have p := congrArg (eval x) (inv_sq_volume z)
  simp only [halfWeight, map_mul, map_pow, map_one, map_smul, smul_eq_mul] at p ⊢
  rw [show eval x (half R) = 1 / 2 from rfl]
  linear_combination p / 4

private theorem gamma_weight (U a b : L) (z : Q) (f h : R)
    (ha : region.mom z a = pack (volumeCovector z f))
    (hb : region.mom z b = pack (volumeCovector z h)) :
    region.calculus.value z ((region.normal (kernel 1) U).N a b) =
      -3 / 8 * avg (f * h * (g z).v) := by
  rw [((region.normal (kernel 1) U).sym z).on_atom]
  change pairing (region.mom z a) ((kernel 1).A z (region.mom z b)) = _
  rw [kernel_pairing, ha, hb, unpack_pack, unpack_pack, Symbol.test, volume_pair,
    one_mul, map_smul, smul_eq_mul]
  rfl

theorem volume_half_gamma (U : L) (z : Q) :
    region.calculus.value z ((region.normal (kernel 1) U).N metric.v halfDensity) =
      -3 / 16 * region.calculus.value z halfDensity := by
  rw [gamma_weight _ _ _ _ _ _ (metric_volume_mom z) (halfDensity_mom z),
    one_mul, weight_volume, map_smul, smul_eq_mul]
  change _ = -3 / 16 * avg (region.read z halfDensity)
  ring

theorem half_gamma (U : L) (z : Q) :
    region.calculus.value z ((region.normal (kernel 1) U).N halfDensity halfDensity) =
      -3 / 32 := by
  rw [gamma_weight _ _ _ _ _ _ (halfDensity_mom z) (halfDensity_mom z), weight_pair,
    map_smul, smul_eq_mul, avg_one]
  norm_num

#print axioms read_halfDensity
#print axioms velocity_halfDensity
#print axioms halfDensity_mom
#print axioms volume_half_gamma
#print axioms half_gamma
end ADM.Quantum
