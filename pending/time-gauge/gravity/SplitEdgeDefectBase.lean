import SplitMixedGap

/-! # The mixed bracket is a difference of squared nearest-neighbor increments -/
noncomputable section
namespace ADM.Split.EdgeDefect
open SplitLimit TorusSpace Filter Finset
open SplitADM Repeat
open KernelMove (D0)
open Transport (Stencil)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- Read the forward neighbor in coordinate zero. -/
def T (n : ℕ) : Stencil n := SplitLimit.shift n (arm 0 r1 n)

/-- One-sided derivative with positive displacement and positive denominator. -/
def forward (n : ℕ) : Stencil n := gridEdge n 0 false

theorem forward_apply (a : Cell n → ℝ) (x : Cell n) :
    forward n a x = (T n a x - a x) / mesh n := by
  change (mesh n)⁻¹ * (T n a x - a x) = _
  rw [div_eq_mul_inv, mul_comm]

def increment (a : Cell n → ℝ) : ℝ := mean n ((T n a - a)^2)

def energy (a : Cell n → ℝ) : ℝ := mean n ((forward n a)^2)

theorem square_eq (a : Cell n → ℝ) :
    (T n a - a)^2 = mesh n ^ 2 • (forward n a)^2 := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Pi.pow_apply, Pi.sub_apply, forward_apply]
  have hm := (mesh_pos n).ne'
  field_simp

theorem increment_eq (a : Cell n → ℝ) : increment a = mesh n ^ 2 * energy a := by
  rw [increment, square_eq, map_smul, smul_eq_mul, energy]

theorem defect_eq (a : Cell n → ℝ) :
    (2 : ℝ) • MixTest.defect (-D0 n) a = -gridEdge n 0 true ((T n a - a)^2) := by
  funext x
  simp only [MixTest.defect, D0, gridDiff, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, gridEdge, LinearMap.id_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
    Pi.mul_apply, smul_eq_mul, show r1.h n = mesh n by simp [r1, Radius.fixed, Radius.h]]
  let k := arm 0 r1 n
  have e : edgeStep n 0 true = -k := rfl
  simp only [e, T, SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk, Pi.pow_apply, Pi.sub_apply,
    Pi.mul_apply, rot_neg]
  simp only [k, neg_add_cancel_right]
  ring

theorem cost_eq (a : Cell n → ℝ) (f : R) :
    MixTest.cost (-D0 n) a f = -mean n (forward n (sample n f) * (T n a - a)^2) := by
  rw [MixTest.cost, ← smul_eq_mul, ← map_smul, ← mul_smul_comm, defect_eq, mul_neg, map_neg,
    mean_gridEdge]
  rfl

/-- The two curvature prescriptions give the same exact answer on these data.
No restriction on the transverse dependence of the profile is needed. -/
theorem brackets (a : Cell n → ℝ) (f : R) :
    let z := AxialData.data 1 a 0 1
    let d := -mean n (forward n (sample n f) * (T n a - a)^2)
    poisson (Transport.generator (D0 n)) ((normal f).grid n) z = d ∧
    poisson (Transport.generator (D0 n)) ((Laplace.normalEdge f).grid n) z = d := by
  exact ⟨(MixTest.centered (MixTest.point_dual n) a f).trans (cost_eq a f),
    (MixTest.edge (MixTest.point_dual n) a f).trans (cost_eq a f)⟩

#print axioms T
#print axioms forward
#print axioms forward_apply
#print axioms increment
#print axioms energy
#print axioms square_eq
#print axioms increment_eq
#print axioms defect_eq
#print axioms cost_eq
#print axioms brackets

end ADM.Split.EdgeDefect
