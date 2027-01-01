import InvariantConformal
import HJProducts

/-! # A contraction between a weighted volume and the full ADM potential

When a(φ) has derivative d, the part differentiating the potential
depends only on a² and a d. Differentiating the common smearing leaves
the term d² times the potential density with the lapse N. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 200000

def kick (z : Q) (N a d : R) : Symbol.Field R :=
  (conformal (N*a) • (g z).q,scalarSpeed (N*d))

theorem kick_sym (z : Q) (N a d : R) : Sym (kick z N a d).1 := by
  intro i j
  simp only [kick,Pi.smul_apply,(g z).sq i j]

theorem scalar_grad (a : Interaction) (u : Interaction) (z : Q) :
    grad chart (region.read z a.val) =
      region.read z a.slope • grad chart (u.state z).φ := by
  funext i
  simp only [grad,Pi.smul_apply,smul_eq_mul,Interaction.state]
  simpa only [Region.read_space,read_scalar,map_mul] using congrArg (region.read z) (a.spatial i)

variable (u : Interaction) (Λ : ℝ) (N : R) (z : Q)

def flux (b c : L) := avg (correction (g z) (u.state z) Λ N (region.read z b) (region.read z c))

theorem flux_add (b c r d : L) :
    flux u Λ N z b c + flux u Λ N z r d = flux u Λ N z (b+r) (c+d) := by
  rw [flux,flux,flux,← map_add,correction_add,map_add,map_add]

def energy (b : L) := integral.avg (N * region.read z b * (g z).energy (u.state z).rest (minimal Λ))

theorem energy_add (b c : L) :
    energy u Λ N z b + energy u Λ N z c = energy u Λ N z (b+c) := by
  rw [energy,energy,energy,map_add (region.read z),mul_add,add_mul,map_add]

theorem energy_delta (a : Interaction) :
    pairing (region.mom z (a.val * energyDensity u Λ))
        (pack (kick z N (region.read z a.val) (region.read z a.slope))) =
      flux u Λ N z (a.val^2) (a.val*a.slope) + (1/2:ℝ) * energy u Λ N z (a.slope^2) := by
  let p := kick z N (region.read z a.val) (region.read z a.slope)
  have hp : Sym p.1 := kick_sym _ _ _ _
  change pairing (region.mom z (localNormal u Λ a.val).U) (pack p) = _
  rw [local_derivative]
  change pairing (region.mom z (potentialDensity u Λ (region.read z a.val))) (pack p) + _ = _
  rw [derivative_potential,project_pack p hp,unpack_pack,a.field,velocity_scalar,project_pack p hp,
    unpack_pack,value_potential]
  congr 1
  · simp only [p,kick,flux,map_pow,map_mul]
    exact weighted_potential (g z) (u.state z) Λ integral N _ _ (scalar_grad a u z)
  · rw [Metric.potential,Metric.H,energy,← average_const integral]
    apply congrArg integral.avg
    simp only [p,kick,scalarSpeed,map_pow,half,constR]
    ring

def weightedWave (u : Interaction) (Λ : ℝ) (a : L) :=
  mult (a * energyDensity u Λ) (atom (metric.v * a))

theorem weighted_kinetic (a : Interaction)
    (hk : (kernel N).A z (region.mom z (metric.v * a.val)) =
      pack (kick z N (region.read z a.val) (region.read z a.slope))) :
    (gravK N (weightedWave u Λ a.val)).val z =
      ((-2 * flux u Λ N z (a.val^2) (a.val*a.slope) - energy u Λ N z (a.slope^2):ℝ):ℂ) := by
  have h := gravK_mul_atom N (a.val * energyDensity u Λ) (metric.v * a.val)
  rw [br_apply,gravK_atom,map_zero,sub_zero] at h
  rw [weightedWave,h]
  let op := normal (Interaction.const 0) 0 N
  change (-2:ℂ) * (atom (op.N _ _)).val z = _
  rw [atom_apply,(op.sym z).on_atom]
  change (-2:ℂ) * (pairing (region.mom z (a.val * energyDensity u Λ))
    ((kernel N).A z (region.mom z (metric.v * a.val))) : ℂ) = _
  rw [hk,energy_delta]
  push_cast
  ring

#print axioms scalar_grad
#print axioms flux_add
#print axioms energy_add
#print axioms energy_delta
#print axioms weighted_kinetic
end ADM.Quantum.Invariant
