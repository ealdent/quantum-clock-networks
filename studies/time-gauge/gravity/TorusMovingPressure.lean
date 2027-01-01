import TorusMovingBase

/-! # Freeze the lapse and shift at a nonuniform reference -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

/-- Evaluate the constrained energy using the reference lapse and shift.
The momentum here includes its complementary component. -/
def pressure (b : Gauge u) (d z : Input) :=
  mass b z * density u d - sigma b z * pair (g (u.core d)).q (u.P d) +
    pair (u.P d) (lie chart (wind b z) (g (u.core d)).q)

theorem mass_sigma (b : Gauge u) (z : Input) (f : R) :
    mass b z * f - sigma b z * (alpha c z.1 • f) = f := by
  apply eval_ext
  intro x
  have hc := u.branch
  rw [sigma,alpha]
  simp only [map_sub,map_mul,map_smul,map_one,smul_eq_mul,Real.exp_neg]
  have hn := (Real.exp_pos z.1).ne'
  field_simp
  ring

theorem pressure_energy (b : Gauge u) (hd : Ball s u.t d) (hr : d.1 = z.1) :
    u.H d = exp z.1 * avg (pressure b d z) := by
  rw [read_energy hd,hr,pressure,map_add,shift_zero b hd,add_zero]
  rw [scalar_reading hd,hr]
  exact congrArg (fun f => exp z.1 * avg f) (mass_sigma b z (density u d)).symm

/-- The momentum derivative is a transverse traceless field in the flat
pairing. This eliminates the nonlinear correction to the momentum increment. -/
def testP (b : Gauge u) (z : Input) :=
  mass b z • TorusMetric.bend (u.core z) (u.P z) -
    sigma b z • (g (u.core z)).q + lie chart (wind b z) (g (u.core z)).q

theorem testP_eq (b : Gauge u) (z : Input) :
    testP b z = (exp z.1 * (-c/4):ℝ) • b.speed z := by
  rw [testP,wind,TorusAtlas.split_lie_scale,TorusAtlas.Gauge.speed,TorusAtlas.residual,
    ← u.metric,TorusMetric.drift,sigma,mass]
  funext i j
  apply eval_ext
  intro x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_add,map_sub,map_smul,map_mul,
    map_one,smul_eq_mul,Real.exp_neg]
  have hn := (Real.exp_pos z.1).ne'
  field_simp
  ring

#print axioms mass_sigma
#print axioms pressure_energy
#print axioms testP_eq

end ADM.Quantum.Motion.Moving
