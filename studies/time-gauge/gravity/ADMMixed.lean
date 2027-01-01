import ADMShifts
import ADMCurvature

/-!
# The mixed bracket and all three deformation brackets

The scalar potential here obeys the spatial chain rule. This is the
only extra condition needed beyond the two-normal bracket. In particular
the kinetic trace and scalar-speed couplings are not fixed in the mixed
or two-shift calculation.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

def LocalPotential (C : Chart R) (z : State R) : Prop :=
  ∀ i, C.d i z.V = z.Vφ * C.d i z.φ

theorem potential_flow (U : Vec R) {z : State R} (h : LocalPotential C z) :
    C.dir U z.V = z.Vφ * C.dir U z.φ := by
  unfold LocalPotential at h
  simp only [Electric.Chart.dir, h, mul_sum, mul_left_comm z.Vφ]

theorem scalar_drag (U : Vec R) (φ : R) :
    lie C U (outer (grad C φ) (grad C φ)) =
      outer (grad C (C.dir U φ)) (grad C φ) + outer (grad C φ) (grad C (C.dir U φ)) := by
  ext i j
  simp only [lie_eq, flow, outer, grad, act, transpose, d_dir, Electric.Chart.dir_mul,
    Pi.add_apply, jac, mul_add, mul_sum, mul_left_comm, mul_comm]
  abel

namespace Metric
variable (g : Metric C) (z : State R) (p : Coupling) (U : Vec R)

theorem lowered_rate :
    loweredChange g.q z.P (lie C U g.q) (momentumRate C U z.P) =
    lie C U (both g.q z.P) + C.div U • both g.q z.P := by
  rw [loweredChange, sym_transpose (lie_sym C U _ g.sq), sym_transpose g.sq]
  simp only [lie_eq, momentumRate, up, both_act, sym_transpose g.sq, flow_act, add_act, act_add,
    act_sub, sub_act, act_assoc, scale_act, act_scale]
  abel

theorem kinetic_rate :
    g.dK z p (g.shiftT U) (momentumRate C U z.P) =
      C.dir U (g.kinetic z p) + 2 * C.div U * g.kinetic z p := by
  have tr : pair (lie C U g.q) z.P + pair g.q (momentumRate C U z.P) =
      densityRate C U (g.tau z) := by
    rw [pair_comm, pair_comm g.q, add_comm, momentum_lie, pair_comm, tau]
  rw [dK, lower_shift, lowered_rate, tr, pair_add, pair_mul, ← add_assoc, momentum_lie,
    kinetic, densityRate, densityRate, C.dir_sub, C.dir_mul, dir_const, pow_two, C.dir_mul]
  ring

theorem ric_rate :
    C.dir U g.ric = -pair (g.shiftT U) (ricci C g.G) +
      pair g.b (ricciChange C g.G (g.change (g.shiftT U))) := by
  have neg (A B : Tensor R) : pair (-A) B = -pair A B := by simp [pair]
  rw [ric, ← up_lie, ← inv_rate, neg, g.ricci_rate]

theorem grad_rate :
    C.dir U (g.normGrad z) =
      -pair (g.shiftT U) (outer (grad C z.φ) (grad C z.φ)) +
      2 * dot (grad C (C.dir U z.φ)) (applyVec g.b (grad C z.φ)) := by
  have neg (A B : Tensor R) : pair (-A) B = -pair A B := by simp [pair]
  rw [normGrad, ← up_lie, ← inv_rate, neg, scalar_drag, pair_add, pair_outer g.b,
    pair_outer g.b, dot_sym g.sb (grad C z.φ), two_mul]

/-- Direct change of the full density in the Hamiltonian direction of
D[U] established by shift_variation. -/
theorem energy_rate (h : LocalPotential C z) :
    (g.energyJet z p (g.shiftT U) (momentumRate C U z.P)
       (C.dir U z.φ) (densityRate C U z.ρ)).2 =
      densityRate C U (g.energy z p) := by
  rw [energy_expansion]
  have hc : C.dir U (2 : R) = 0 := by simpa only [constR, map_ofNat] using (dir_const (C := C) U 2)
  have hh : C.dir U (half R) = 0 := dir_const _ _
  simp only [first, localPart, invvol_rate, vol_rate, kinetic_rate, dens, scale_pair,
    energy, densityRate, Electric.Chart.dir_add, Electric.Chart.dir_mul,
    Electric.Chart.dir_sub, pow_two, dir_const, hc, hh, potential_flow U h, grad_rate, ric_rate]
  linear_combination -(constR R p.B * g.v *
    dot (grad C (C.dir U z.φ)) (applyVec g.b (grad C z.φ))) * (two_half (R := R))

variable (L : Integral C) (N M : R)

def mixedBracket : ℝ :=
  L.avg (N * (g.energyJet z p (g.shiftT U) (momentumRate C U z.P)
    (C.dir U z.φ) (densityRate C U z.ρ)).2)

theorem normal_shift (h : LocalPotential C z) :
    g.mixedBracket z p U L N = -g.H z p L (C.dir U N) := by
  rw [mixedBracket, energy_rate _ _ _ _ h, smear_density, H]

/-- The complete three-dimensional hypersurface deformation algebra
with a local scalar, in the convention {H[N],D[U]} = -H[U(N)]. -/
theorem deformation_algebra (h : LocalPotential C z) (hl : p.lam = 1/2) (hs : p.A * p.B = 1)
    (V : Vec R) :
    g.shiftBracket z L U V = g.D z L (C.br U V) ∧
    g.mixedBracket z p U L N = -g.H z p L (C.dir U N) ∧
    g.canonicalBracket z p L N M = g.D z L (g.metricShift N M) :=
  ⟨g.shift_shift z L U V, g.normal_shift z p U L N h, g.einstein z p L N M hl hs⟩

end Metric
#print axioms Metric.kinetic_rate
#print axioms Metric.ric_rate
#print axioms Metric.grad_rate
#print axioms Metric.energy_rate
#print axioms Metric.normal_shift
#print axioms Metric.deformation_algebra
end ADM
